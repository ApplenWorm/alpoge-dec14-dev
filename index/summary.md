# Index summary

Built by `tools/build_index.py` from `Arithmetic/` (read-only). Database: `index/repo.sqlite`.
Parser: line-oriented regex (imports, namespace/section scope stack, declaration headers
truncated at first `:=`); see `docs/method-and-scope.md` for limits. This file regenerates.

## Corpus

- Projects: 15 (project-01, project-02, project-03, project-04, project-05, project-06, project-07, project-08, project-09, project-10, project-11, project-12, project-13, project-zeros, project-zilber-pink)
- File instances: 100481
- Unique contents (sha256): 39600
- Distinct (relpath, sha256) variants: 39616
- Distinct relpaths: 35529
- Distinct modules: 35529
- Declaration rows across variants: 402484
- Import rows across variants: 122097
- Distinct obfuscated ids referenced: 282309 (217006 also declared as a base name somewhere)
- Unplaced topo nodes (cycles or unresolved): 0

## Files / modules by layer

| layer | file instances | distinct modules |
|---|---|---|
| P | 96952 | 34860 |
| Q | 903 | 62 |
| R | 2490 | 498 |
| Statements | 119 | 107 |
| root | 17 | 2 |

## Declaration kinds (across distinct variants)

| kind | rows |
|---|---|
| theorem | 282476 |
| def | 79744 |
| lemma | 30482 |
| structure | 4606 |
| abbrev | 4019 |
| instance | 933 |
| class | 120 |
| inductive | 104 |

## Dominant declaration roots (by enclosing-namespace root, across variants)

| root | declaration rows | modules defining under root |
|---|---|---|
| w439130 | 138496 | 13561 |
| w357961 | 64143 | 2268 |
| w581521 | 34082 | 2524 |
| w387988 | 29087 | 3215 |
| w883580 | 16399 | 1695 |
| w920300 | 14154 | 2664 |
| w403962 | 13181 | 1184 |
| w399838 | 8983 | 716 |
| w947660 | 8694 | 494 |
| w228282 | 5970 | 436 |
| w675311 | 5897 | 943 |
| w595962 | 5817 | 718 |
| w810138 | 5203 | 435 |
| w955610 | 3254 | 80 |
| w733392 | 3177 | 199 |
| w175273 | 2752 | 193 |
| w258468 | 2381 | 348 |
| w211692 | 1987 | 66 |
| w803620 | 1884 | 210 |
| v648205 | 1834 | 429 |
| w901613 | 1712 | 127 |
| w341306 | 1596 | 284 |
| w740347 | 1366 | 94 |
| w475972 | 1366 | 2 |
| w249175 | 1364 | 145 |

## Topological layers (module graph, internal edges only)

Layer 0 = no internal imports. Values are 1+max(dep layers), computed on the canonical-variant
module graph (one content per module; see `docs/method-and-scope.md`). Range here:
0..271.

| topo_layer | modules |
|---|---|
| 0 | 1592 |
| 1 | 854 |
| 2 | 844 |
| 3 | 991 |
| 4 | 1141 |
| 5 | 1290 |
| 6 | 1217 |
| 7 | 1156 |
| 8 | 1024 |
| 9 | 989 |
| 10 | 815 |
| 11 | 706 |
| 12 | 990 |
| 13 | 852 |
| 14 | 746 |
| 15 | 423 |
| 16 | 449 |
| 17 | 338 |
| 18 | 259 |
| 19 | 419 |
| 20 | 359 |
| 21 | 323 |
| 22 | 269 |
| 23 | 211 |
| 24 | 179 |
| 25 | 184 |
| 26 | 155 |
| 27 | 185 |
| 28 | 179 |
| 29 | 239 |
| 30 | 256 |
| 31 | 186 |
| 32 | 197 |
| 33 | 162 |
| 34 | 120 |
| 35 | 74 |
| 36 | 79 |
| 37 | 82 |
| 38 | 75 |
| 39 | 57 |
| 40 | 45 |
| 41 | 43 |
| 42 | 32 |
| 43 | 33 |
| 44 | 30 |
| 45 | 39 |
| 46 | 45 |
| 47 | 34 |
| 48 | 34 |
| 49 | 33 |
| 50 | 34 |
| 51 | 24 |
| 52 | 28 |
| 53 | 32 |
| 54 | 38 |
| 55 | 27 |
| 56 | 30 |
| 57 | 33 |
| 58 | 27 |
| 59 | 30 |
| 60 | 27 |
| 61 | 35 |
| 62 | 23 |
| 63 | 26 |
| 64 | 21 |
| 65 | 14 |
| 66 | 19 |
| 67 | 25 |
| 68 | 28 |
| 69 | 33 |
| 70 | 42 |
| 71 | 46 |
| 72 | 38 |
| 73 | 32 |
| 74 | 26 |
| 75 | 33 |
| 76 | 28 |
| 77 | 40 |
| 78 | 28 |
| 79 | 58 |
| 80 | 27 |
| 81 | 26 |
| 82 | 27 |
| 83 | 18 |
| 84 | 19 |
| 85 | 26 |
| 86 | 19 |
| 87 | 13 |
| 88 | 13 |
| 89 | 7 |
| 90 | 10 |
| 91 | 14 |
| 92 | 16 |
| 93 | 16 |
| 94 | 10 |
| 95 | 11 |
| 96 | 8 |
| 97 | 5 |
| 98 | 3 |
| 99 | 2 |
| 100 | 2 |
| 101 | 2 |
| 102 | 3 |
| 103 | 2 |
| 104 | 1 |
| 105 | 1 |
| 106 | 1 |
| 107 | 10 |
| 108 | 12 |
| 109 | 20 |
| 110 | 26 |
| 111 | 23 |
| 112 | 21 |
| 113 | 35 |
| 114 | 27 |
| 115 | 41 |
| 116 | 79 |
| 117 | 41 |
| 118 | 43 |
| 119 | 114 |
| 120 | 84 |
| 121 | 72 |
| 122 | 97 |
| 123 | 79 |
| 124 | 172 |
| 125 | 229 |
| 126 | 239 |
| 127 | 296 |
| 128 | 424 |
| 129 | 489 |
| 130 | 474 |
| 131 | 511 |
| 132 | 471 |
| 133 | 344 |
| 134 | 324 |
| 135 | 197 |
| 136 | 168 |
| 137 | 182 |
| 138 | 236 |
| 139 | 305 |
| 140 | 373 |
| 141 | 343 |
| 142 | 214 |
| 143 | 167 |
| 144 | 123 |
| 145 | 98 |
| 146 | 49 |
| 147 | 36 |
| 148 | 50 |
| 149 | 21 |
| 150 | 14 |
| 151 | 10 |
| 152 | 5 |
| 153 | 3 |
| 154 | 3 |
| 155 | 3 |
| 156 | 3 |
| 157 | 4 |
| 158 | 14 |
| 159 | 16 |
| 160 | 10 |
| 161 | 5 |
| 162 | 6 |
| 163 | 6 |
| 164 | 9 |
| 165 | 7 |
| 166 | 30 |
| 167 | 9 |
| 168 | 9 |
| 169 | 2 |
| 170 | 4 |
| 171 | 6 |
| 172 | 3 |
| 173 | 3 |
| 174 | 3 |
| 175 | 3 |
| 176 | 4 |
| 177 | 41 |
| 178 | 75 |
| 179 | 82 |
| 180 | 73 |
| 181 | 56 |
| 182 | 61 |
| 183 | 24 |
| 184 | 27 |
| 185 | 56 |
| 186 | 55 |
| 187 | 104 |
| 188 | 107 |
| 189 | 112 |
| 190 | 121 |
| 191 | 131 |
| 192 | 177 |
| 193 | 161 |
| 194 | 164 |
| 195 | 129 |
| 196 | 147 |
| 197 | 191 |
| 198 | 261 |
| 199 | 239 |
| 200 | 149 |
| 201 | 74 |
| 202 | 92 |
| 203 | 105 |
| 204 | 91 |
| 205 | 120 |
| 206 | 235 |
| 207 | 100 |
| 208 | 127 |
| 209 | 79 |
| 210 | 69 |
| 211 | 94 |
| 212 | 120 |
| 213 | 102 |
| 214 | 87 |
| 215 | 116 |
| 216 | 61 |
| 217 | 53 |
| 218 | 30 |
| 219 | 46 |
| 220 | 67 |
| 221 | 43 |
| 222 | 26 |
| 223 | 38 |
| 224 | 38 |
| 225 | 51 |
| 226 | 56 |
| 227 | 53 |
| 228 | 42 |
| 229 | 37 |
| 230 | 40 |
| 231 | 36 |
| 232 | 41 |
| 233 | 30 |
| 234 | 29 |
| 235 | 35 |
| 236 | 17 |
| 237 | 11 |
| 238 | 21 |
| 239 | 16 |
| 240 | 20 |
| 241 | 32 |
| 242 | 16 |
| 243 | 43 |
| 244 | 33 |
| 245 | 22 |
| 246 | 41 |
| 247 | 32 |
| 248 | 32 |
| 249 | 24 |
| 250 | 13 |
| 251 | 17 |
| 252 | 15 |
| 253 | 13 |
| 254 | 13 |
| 255 | 12 |
| 256 | 12 |
| 257 | 8 |
| 258 | 8 |
| 259 | 7 |
| 260 | 4 |
| 261 | 3 |
| 262 | 3 |
| 263 | 3 |
| 264 | 2 |
| 265 | 3 |
| 266 | 3 |
| 267 | 2 |
| 268 | 1 |
| 269 | 1 |
| 270 | 3 |
| 271 | 3 |

## Notes

- Cross-project deduplication is by content hash, so a module present unchanged in 15 projects
  is parsed once and weighted by instance counts in `symbol_refs` / `namespaces_summary`.
- The global module graph unions edges over variants of a module; per-variant edges are kept
  in the `imports` table (`src_relpath`, `src_sha256`).
- Statement dependency counts use that unioned graph; see `statement_dependencies.md`.
