# Contributing

Cowboy uses [lovell](https://github.com/DilermandoQueiroz/lovell) to check every change. You need
[rustup](https://rustup.rs), which installs the toolchain pinned in `rust-toolchain.toml`,
[uv](https://docs.astral.sh/uv/), and Python 3.11 or newer as `python3`. Before you open a pull request,
run:

```
uvx lovell check
uvx lovell review
```

`check` runs the formatters, the linters, the Rust tests and lovell's gates. It also builds the Python
package and runs its tests. CI runs all of it again. `review` sends your change to Codex and runs only
on your machine, because CI has no Codex login. Fix the findings you can confirm, and say in the pull
request why you reject the others.

## Review with Codex

Codex can open files beyond the diff, and what it opens goes to OpenAI. Its read-only sandbox stops
writes, not reads outside the repository. So the review needs a profile that confines Codex, and
stops while `LOVELL_CODEX_PROFILE` is unset. Create `lovell.config.toml` in your Codex home, which is
`~/.codex` unless `CODEX_HOME` says otherwise:

```toml
[permissions.lovell.filesystem]
":minimal" = "read"

[permissions.lovell.filesystem.":workspace_roots"]
"." = "read"
```

Then run `export LOVELL_CODEX_PROFILE=lovell`. If Codex is installed outside the system folders, add
its real folder to the first table, as `"/path/to/codex" = "read"`. Leave `sandbox_mode` out of your
Codex configuration, because it replaces the profile. Before the first review, ask Codex under this
profile to read a harmless file outside the checkout, and check that it fails.

The profile does not confine MCP servers or connectors, and Codex can still read ignored files in
the checkout. lovell's
[CONTRIBUTING.md](https://github.com/DilermandoQueiroz/lovell/blob/main/CONTRIBUTING.md#review-with-codex)
has the details.
