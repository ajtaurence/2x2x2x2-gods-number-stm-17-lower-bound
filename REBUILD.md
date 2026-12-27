# Rebuilding STM17 from source

## Prerequisites

Install Git, the Lean toolchain pinned in `lean-toolchain`, and a
working C toolchain. The Lake recipe calls `cc` and selects GNU BFD with
`-fuse-ld=bfd` when linking the search library. Linux x86-64 is the
verified platform. The search needs 48 GiB of free memory.
[Benchmark](BENCHMARK.md)

## Build with Lake

Run these commands from the package directory.

```sh
lake exe cache get
lake -KproofThreads=32 build
```

Lake stores imports and build output in `.lake/`. The first command
fetches compiled library imports at the revisions in `lake-manifest.json`.
To build those imports from source, omit the cache command. The second
builds the proof modules and the native search library from the Lean source.
It then runs the complete search in
[`SearchResult.lean`](STM17/SearchResult.lean).

`proofThreads` sets the number of search workers. The default is four. Fewer
workers make the search slower, but need nearly as much memory, because the
three largest parts of the search run at the same time. Lean stops with an
error if it uses more than 48 GiB. With more than 32 workers, raise this limit
with `-KproofMemory=##`, in MB. The search saves no partial progress, so an interrupted build
starts it again.

The default build includes the [theorem audit](Audit.lean), which checks
the public statement and its exact axiom dependencies. To run the audit
again using already compiled modules, run `lake env lean Audit.lean`.
[Trust assumptions](README.md#what-you-need-to-trust)

Opening `STM17.lean`, `Audit.lean` or `SearchResult.lean` in an editor with
Lean support also starts the search.

## Audit with a release cache

The optional proof cache lets you import the compiled theorem and check
its statement and axiom dependencies without repeating the search. The
cached audit has been tested on Linux x86-64 with the pinned Lean version.
Download the proof cache and its `.sha256` file from the release that
matches your source checkout, then run these commands from the package
directory. Check that each command succeeds before continuing.

```sh
sha256sum -c stm17-proof-cache.tar.gz.sha256
lake exe cache get
mkdir -p .lake
tar -xzf stm17-proof-cache.tar.gz -C .lake
sha256sum --check --quiet .lake/stm17-proof-cache/source-inputs.sha256
lake env sh -c '
  export LEAN_PATH="$PWD/.lake/stm17-proof-cache/lib/lean:$LEAN_PATH"
  exec lean Audit.lean
'
```

The audit prints the statement of the search axiom, which says that the
search returned `true`. The cache cannot show that the search was really
run. To check that, follow the [source build instructions](#build-with-lake).

Everything except the search builds in about a minute. These commands build
those modules and compare them with the cached ones.

```sh
lake build STM17.PairSearch
(cd .lake/build/lib/lean && find . -name '*.olean*' ! -name '*.hash' \
  -exec cmp {} ../../../stm17-proof-cache/lib/lean/{} \;)
```

No output from the second command means that every file it compared is identical.
The cache also contains `build.log`, the output of the complete build.
