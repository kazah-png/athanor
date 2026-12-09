# Python integration layer

Optional, provider-independent access to external language models.

* `integrations/provider.py` — `ModelConfig`, `Provider`, `NullProvider`,
  `OpenAICompatibleProvider`, request logging, retries, timeouts.
* Without `ATHANOR_AI_BASE_URL` and `ATHANOR_AI_MODEL`, a `NullProvider` is
  used and the Rust pipeline runs entirely on deterministic strategies.

```bash
python python/integrations/provider.py   # prints configuration, no network
```

Environment:

| Variable | Purpose |
|---|---|
| `ATHANOR_AI_BASE_URL` | e.g. `http://localhost:1234/v1` |
| `ATHANOR_AI_MODEL` | model identifier |
| `ATHANOR_AI_KEY_ENV` | name of the env var holding the key (default `ATHANOR_AI_API_KEY`) |

Security: nothing here can mark a statement verified. Logs record
`"trusted_as_proof": false` on every request and response.
