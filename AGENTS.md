<!-- lovell:start -->
## lovell

This repository uses [lovell](https://github.com/DilermandoQueiroz/lovell): be strict about
what must be true when work lands, and free in how you get there.

Before a pull request, run `uvx lovell check` and fix every line it prints. Each line names
the cause and the fix. When `lovell.toml` names a `reviewer`, run `uvx lovell review` too and
answer each finding.

### Engineering

- The project's checks pass.
- The change does exactly what was asked, in the smallest diff that delivers it. List
  follow-ups instead of doing them.
- A behaviour change ships with a test that fails before and passes after. A bug fix starts
  with the test that reproduces it.
- You ran what you built, and the evidence (test output, screenshots) is in the report.
- When a human corrects you, the fix becomes a check, not a line of prose.
<!-- lovell:end -->
