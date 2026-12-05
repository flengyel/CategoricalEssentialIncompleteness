# Serial WSL2 replay of CEI v204

The native verifier exited 0 at `75d232cc374a9e8119348685464c75feb37c5bde` and recorded success on all 2,675 commands. The run started at 2026-12-04T15:37:02.757139+00:00 and finished its six follow-up checks at 2026-12-05T01:05:39.756559+00:00. [Tested correspondence](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/75d232cc374a9e8119348685464c75feb37c5bde/FORMALIZATION_STATUS_V204.md) · [Native receipt](verification.json.gz) · [Command logs](commands.tar.gz)

## Inputs and kernel evidence

The run used Lean (version 4.35.0-rc2, x86_64-unknown-linux-gnu, commit 11acb17ec6b07a8f9e9173e6845197929540936b, Release). All 16 package checkouts matched their pins and were clean at the beginning and end of native verification. The verification input hashes agree with 3,320 Git blobs at the tested commit. [Dependency revisions](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/75d232cc374a9e8119348685464c75feb37c5bde/Lean/lake-manifest.json) · [Input reconciliation](replay.json)

The verifier checked 2,667 edition modules with warnings treated as errors. Its transitive axiom audit records 1,274 retained declarations and 50,652 current declarations. The recorded axiom union is `Classical.choice`, `Quot.sound`, `propext`. The final focused command replayed `CategoricalEssentialIncompleteness.V46ForkEndpointStrictness` with Lean’s kernel checker. [Complete command records](commands.tar.gz)

| File or input set | SHA-256 |
| --- | --- |
| Decompressed native receipt | `0f0fa2dd8763c8619e1fd1f76c7e4c6df52453a1c7836234420a64cdd1e3ff25` |
| Command archive | `0708815f461beb330cb5d7326816415ef5ad606bbddcce2f73f45d513870b904` |
| Native input snapshot | `9c52b13480578d91ce71efb9c90f97e30750e537a1b6ca7a5dda3a8301213de9` |
| Selected correspondence | `35a673a54096dee5f09817857fab22f32982e3eba4b08be75ca7d9cc1b7aded0` |
| Manuscript PDF | `39fdf483944eb0aebba0887101949440a5b50b4bd43848f4d0af3574a09c4f3b` |
| Manuscript source archive | `47442c57f7b73e3985c967558830f71792fc80bd7dffa6bc40b480e84d1d3b37` |

## Guard and follow-up commands

The probe recorded a memory limit of 5,999,996,928 bytes, a swap limit of 0 bytes, `LEAN_NUM_THREADS=1` and 0 OOM kills. The table lists kernel readings in bytes. A dash indicates that the command ran outside the guard or the specified counter was not recorded. [Resource observations and command lines](replay.json)

| Command | Exit | Memory peak | Swap peak | OOM | OOM kills |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full edition verifier | 0 | 5001994240 | 0 | 0 | 0 |
| Axiom parser tests | 0 | — | — | — | — |
| Manuscript-only verification | 0 | — | — | — | — |
| Palomar target build | 0 | 621264896 | 0 | 0 | 0 |
| Strict challenge check | 0 | 288010240 | 0 | 0 | 0 |
| Strict manuscript checks | 0 | 413995008 | 0 | 0 | 0 |
| Fork endpoint kernel replay | 0 | 1133432832 | 0 | 0 | 0 |

The archive includes the driver’s own command, exit status, toolchain and dependency manifest, the individual native command logs, and the guard and focused logs. [Archive digests](SHA256SUMS)
