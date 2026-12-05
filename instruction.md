채점 방식
- 제출 폴더(watercheck)에서 `dune build --profile release`로 빌드한 뒤, ` dune exec watercheck -- -analyze <파일> (_build/default/bin/main.exe -analyze <파일>)`의 출력으로 채점합니다.
- 채점할 때 bin/main.ml, lib/lexer.mll, lib/parser.mly, lib/syntax.ml은 배포한 파일(Commit cd2bf60)로 바꿉니다. 이 파일들을 수정한 내용은 반영되지 않습니다.
- 따라서 Analyzer.analysis와 Analyzer.watermarks의 이름과 타입은 배포본 그대로 유지해 주세요. 분석에 필요한 설정은 lib 안에서 정해 주세요.
- 표준 출력에는 -analyze 결과 한 줄만 나와야 합니다. 디버그 출력은 지우거나 표준 에러(stderr)로 보내 주세요.
- 테스트 하나에 제한 시간이 둘 예정으로 시간 초과, 예외, 빌드 실패는 해당 테스트 실패로 처리합니다.
- OCaml 5.3.0 표준 라이브러리와 dune, menhir 외의 라이브러리는 쓸 수 없습니다.
- 특정 테스트 파일을 알아보고 따로 처리하는 코드는 금지합니다.