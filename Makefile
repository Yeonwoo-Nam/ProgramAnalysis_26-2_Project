.DEFAULT_GOAL := all
COMMON_THEORIES := $(shell find src/Common -iname '*.v' | sort)
PROJECT12_THEORIES := $(shell find src/Project12 -iname '*.v' 2>/dev/null | sort)
PROJECT3_THEORIES := $(shell find src/Project3 -iname '*.v' | sort)
PROJECT12_CORE := $(filter-out src/Project12/Examples/%,$(PROJECT12_THEORIES))
PROJECT3_CORE := $(filter-out src/Project3/Examples/%,$(PROJECT3_THEORIES))
CORE_THEORIES := $(COMMON_THEORIES) $(PROJECT12_CORE) $(PROJECT3_CORE)
SUPPORTED_THEORIES := $(COMMON_THEORIES) $(PROJECT12_THEORIES) $(PROJECT3_THEORIES)
THEORIES := $(SUPPORTED_THEORIES)
COQ_OPTIONS = $(shell sed -n '/^-/p' _CoqProject)

.PHONY: all core project12 project3 project12-core project3-core audit audit-project12 audit-project3 clean FORCE

FORCE:

all: Makefile.coq $(SUPPORTED_THEORIES)
	$(MAKE) -f Makefile.coq -j1 $(patsubst %.v,%.vo,$(SUPPORTED_THEORIES))

core: Makefile.coq $(CORE_THEORIES)
	$(MAKE) -f Makefile.coq -j1 $(patsubst %.v,%.vo,$(CORE_THEORIES))

project12-core: Makefile.project12.coq $(COMMON_THEORIES) $(PROJECT12_CORE)
	$(MAKE) -f Makefile.project12.coq -j1 $(patsubst %.v,%.vo,$(COMMON_THEORIES) $(PROJECT12_CORE))

project3-core: Makefile.project3.coq $(COMMON_THEORIES) $(PROJECT3_CORE)
	python3 scripts/rocq_dependencies.py --check
	$(MAKE) -f Makefile.project3.coq -j1 $(patsubst %.v,%.vo,$(COMMON_THEORIES) $(PROJECT3_CORE))

project12: Makefile.project12.coq $(COMMON_THEORIES) $(PROJECT12_THEORIES)
	$(MAKE) -f Makefile.project12.coq -j1 $(patsubst %.v,%.vo,$(COMMON_THEORIES) $(PROJECT12_THEORIES))

project3: Makefile.project3.coq $(COMMON_THEORIES) $(PROJECT3_THEORIES)
	python3 scripts/rocq_dependencies.py --check
	$(MAKE) -f Makefile.project3.coq -j1 $(patsubst %.v,%.vo,$(COMMON_THEORIES) $(PROJECT3_THEORIES))

audit: audit-project12 audit-project3

audit-project12: project12
	coqtop -quiet -batch -R src DAnalyzer -l src/Project12/Examples/Assumptions.v
	coqchk -silent -R src DAnalyzer DAnalyzer.Project12.Abstract.TransitionSound DAnalyzer.Project12.Abstract.InterpreterSound DAnalyzer.Project12.Examples.Examples DAnalyzer.Project12.Examples.InterpreterExamples DAnalyzer.Project12.Examples.NonLatticeDomain DAnalyzer.Project12.Watermark.ResidueSet DAnalyzer.Project12.Watermark.Residues DAnalyzer.Project12.Watermark.AbstractMemory DAnalyzer.Project12.Watermark.Numeric DAnalyzer.Project12.Watermark.Operators DAnalyzer.Project12.Watermark.OperatorProperty DAnalyzer.Project12.Watermark.Domain DAnalyzer.Project12.Examples.WatermarkExamples DAnalyzer.Project12.Examples.ExecutableExamples DAnalyzer.Project12.Examples.TexAlignment

audit-project3: project3
	coqtop -quiet -batch -R src DAnalyzer -l src/Project3/Examples/Assumptions.v
	coqchk -silent -R src DAnalyzer DAnalyzer.Project3.Executable.Soundness DAnalyzer.Project3.Executable.MachineInt DAnalyzer.Project3.Skeleton.Interpreter DAnalyzer.Project3.Examples.VerifiedExamples

# Match FlowDown: discover sources on every invocation, but keep the project
# timestamp stable unless its contents change (including moves/removals).
_CoqProject: FORCE
	@(echo '-arg -w -arg -deprecated-hint-without-locality'; \
	 echo '-arg -w -arg -deprecated-instance-without-locality'; \
	 echo '-arg -w -arg -notation-incompatible-prefix'; \
	 echo '-arg -w -arg -notation-overriden'; \
	 echo '-arg -w -arg -ambiguous-paths'; \
	 echo '-arg -w -arg -redundant-canonical-projection'; \
	 echo '-arg -w -arg -cannot-define-projection'; \
	 echo '-R src DAnalyzer'; \
	 echo $(THEORIES)) > $@.tmp
	@if cmp -s $@.tmp $@; then \
	  rm -f $@.tmp; \
	else \
	  mv $@.tmp $@; \
	  rm -f .Makefile.coq.d; \
	fi

Makefile.coq: Makefile _CoqProject
	coq_makefile -f _CoqProject -o Makefile.coq

Makefile.project12.coq: Makefile _CoqProject
	coq_makefile $(COQ_OPTIONS) $(COMMON_THEORIES) $(PROJECT12_THEORIES) -o $@

Makefile.project3.coq: Makefile _CoqProject
	coq_makefile $(COQ_OPTIONS) $(COMMON_THEORIES) $(PROJECT3_THEORIES) -o $@

clean:
	@if test -f Makefile.coq; then $(MAKE) -f Makefile.coq clean; fi
	@if test -f Makefile.project12.coq; then $(MAKE) -f Makefile.project12.coq clean; fi
	@if test -f Makefile.project3.coq; then $(MAKE) -f Makefile.project3.coq clean; fi

WATERCHECK_SWITCH := $(abspath watercheck)
.PHONY: watercheck-extract watercheck watercheck-check watercheck-benchmark watercheck-package

watercheck-extract: project3-core
	mkdir -p watercheck/verified_core
	coqc -q -R src DAnalyzer extraction/ExtractWatercheck.v
	python3 scripts/extraction_manifest.py

watercheck: watercheck-extract
	opam exec --switch=$(WATERCHECK_SWITCH) -- dune build --root watercheck

watercheck-check: audit-project3 watercheck
	python3 tests/test_watercheck.py

watercheck-benchmark: watercheck
	opam exec --switch=$(WATERCHECK_SWITCH) -- dune build --root watercheck tests/checks.exe
	python3 scripts/benchmark_watercheck.py

watercheck-package: watercheck-check
	python3 scripts/package_watercheck.py
	python3 scripts/test_watercheck_package.py _build/watercheck-source.tar.gz --rocq
