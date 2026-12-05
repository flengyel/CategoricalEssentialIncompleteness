# Serial WSL2 replay of CEI v204

The native verifier exited 0 at `707e2324aa4c2fb6a75b7607a3f4395ab72df8b4` and recorded success on all 2,675 commands. The run started at 2026-12-05T07:01:58.779722+00:00 and finished its six follow-up checks at 2026-12-05T16:38:51.337827+00:00. [Tested correspondence](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/FORMALIZATION_STATUS_V204.md) · [Native receipt](verification.json.gz) · [Command logs](commands.tar.gz)

## Inputs and kernel evidence

The run used Lean (version 4.35.0-rc2, x86_64-unknown-linux-gnu, commit 11acb17ec6b07a8f9e9173e6845197929540936b, Release). All 16 package checkouts matched their pins and were clean at the beginning and end of native verification. The verification input hashes agree with 3,318 Git blobs at the tested commit. [Dependency revisions](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/Lean/lake-manifest.json) · [Input reconciliation](replay.json)

The verifier checked 2,667 edition modules with warnings treated as errors. Its transitive axiom audit records 1,274 retained declarations and 50,652 current declarations. The recorded axiom union is `Classical.choice`, `Quot.sound`, `propext`. The final focused command replayed `CategoricalEssentialIncompleteness.V46ForkEndpointStrictness` with Lean’s kernel checker. [Complete command records](commands.tar.gz)

The manuscript at this commit comprises one PDF and its 26 recursive TeX inputs. The replay summary lists the SHA-256 of every manuscript file. For the combined digest below, encode the sorted TeX path-to-SHA-256 map as compact JSON in UTF-8. [Release manifest](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/MANUSCRIPT_CURRENT.json) · [Manuscript permission](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/manuscript/NOTICE.md)

| File or input set | SHA-256 |
| --- | --- |
| Decompressed native receipt | `1a3b0f25bf97a06dc06a580c66133607b1e59fd420c2897c05eb259accfd58bd` |
| Command archive | `30d226d0af5bb4f1b89ecc615c571910e32cae4f688c604db1821c6c877f6c22` |
| Native input snapshot | `533c4f16b46f04b55c79f7991122fba25b79fa5b00600734d16935757f777384` |
| Selected correspondence | `d92bc135865c77939e3c8aa0ccd8374855a184d3a646c9f6233446f35c081ca4` |
| Manuscript PDF | `39fdf483944eb0aebba0887101949440a5b50b4bd43848f4d0af3574a09c4f3b` |
| 26 TeX files, sorted manifest digest map | `2cde80f02584f4db7a45395f32ac1bcdd80da8e9ea7faf91569a064227256496` |

## Guard and follow-up commands

The probe recorded a memory limit of 5,999,996,928 bytes, a swap limit of 0 bytes, `LEAN_NUM_THREADS=1` and 0 OOM kills. The table lists kernel readings in bytes. A dash indicates that the command ran outside the guard or the specified counter was not recorded. [Resource observations and command lines](replay.json)

| Command | Exit | Memory peak | Swap peak | OOM | OOM kills |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full edition verifier | 0 | 5000519680 | 0 | 0 | 0 |
| Axiom parser tests | 0 | — | — | — | — |
| Manuscript-only verification | 0 | — | — | — | — |
| Palomar target build | 0 | 561070080 | 0 | 0 | 0 |
| Strict challenge check | 0 | 293249024 | 0 | 0 | 0 |
| Strict manuscript checks | 0 | 411054080 | 0 | 0 | 0 |
| Fork endpoint kernel replay | 0 | 1162268672 | 0 | 0 | 0 |

The archive includes the driver’s own command, exit status, toolchain and dependency manifest, the individual native command logs, and the guard and focused logs. [Archive digests](SHA256SUMS)
