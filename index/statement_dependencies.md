# Per-statement transitive dependency counts

One row per `*Proved*.lean` file (56 files). Counts are distinct internal modules in the
transitive closure over the unioned module graph starting at the Proved file's module.

| project | proved_file | direct_internal | transitive_total | P | Q | R | Statements | max_topo_layer |
|---|---|---|---|---|---|---|---|---|
| project-01 | `Statements/BombieriLangConjectureProvedB.lean` | 2 | 3420 | 2859 | 62 | 498 | 1 | 198 |
| project-01 | `Statements/LangSilvermanConjectureProved.lean` | 2 | 10358 | 10295 | 62 | 0 | 1 | 235 |
| project-01 | `Statements/ShafarevichVarietiesProvedA.lean` | 2 | 5903 | 5342 | 62 | 498 | 1 | 221 |
| project-01 | `Statements/ShafarevichVarietiesProvedB.lean` | 2 | 7514 | 6953 | 62 | 498 | 1 | 225 |
| project-01 | `Statements/SzpiroConjectureSharpProvedF.lean` | 2 | 4618 | 4555 | 62 | 0 | 1 | 221 |
| project-01 | `Statements/TorsionConjectureProved.lean` | 2 | 6691 | 6628 | 62 | 0 | 1 | 230 |
| project-02 | `Statements/AbcInequalityRelativeProvedB.lean` | 2 | 3530 | 3467 | 62 | 0 | 1 | 213 |
| project-02 | `Statements/BogomolovMiyaokaYauProved.lean` | 3 | 8339 | 7777 | 62 | 498 | 2 | 222 |
| project-02 | `Statements/EffectiveFaltingsProved.lean` | 3 | 3971 | 3907 | 62 | 0 | 2 | 212 |
| project-02 | `Statements/EffectiveShafarevichProved.lean` | 2 | 3288 | 3224 | 62 | 0 | 2 | 206 |
| project-02 | `Statements/SharpMordellConjectureProved.lean` | 5 | 7927 | 7365 | 62 | 498 | 2 | 224 |
| project-03 | `Statements/EffectiveMordellProved.lean` | 3 | 3886 | 3822 | 62 | 0 | 2 | 214 |
| project-03 | `Statements/EffectiveMordellSharpProvedA.lean` | 2 | 3189 | 3126 | 62 | 0 | 1 | 214 |
| project-03 | `Statements/EffectiveRidoutProved.lean` | 2 | 3248 | 3185 | 62 | 0 | 1 | 215 |
| project-03 | `Statements/ErdosSzemerediProved.lean` | 2 | 4037 | 3974 | 62 | 0 | 1 | 220 |
| project-03 | `Statements/FueterPolyaExplicitProved.lean` | 2 | 3252 | 3189 | 62 | 0 | 1 | 215 |
| project-03 | `Statements/HeightConjectureProved.lean` | 3 | 6556 | 6492 | 62 | 0 | 2 | 227 |
| project-03 | `Statements/SkolemPositivityProved.lean` | 3 | 2873 | 2810 | 62 | 0 | 1 | 208 |
| project-03 | `Statements/SkolemProblemProved.lean` | 6 | 3353 | 3290 | 62 | 0 | 1 | 216 |
| project-03 | `Statements/UniformMordellCountSharpProvedC.lean` | 2 | 4550 | 4487 | 62 | 0 | 1 | 220 |
| project-04 | `Statements/BombieriLangHeightsProvedA.lean` | 3 | 6286 | 5725 | 62 | 498 | 1 | 217 |
| project-04 | `Statements/BombieriLangHypersurfaceProved.lean` | 3 | 5943 | 5382 | 62 | 498 | 1 | 217 |
| project-04 | `Statements/SerreUniformityQuestionProvedWB.lean` | 2 | 4239 | 4176 | 62 | 0 | 1 | 218 |
| project-04 | `Statements/UniformBombieriLangProved.lean` | 2 | 6127 | 5566 | 62 | 498 | 1 | 218 |
| project-05 | `Statements/BombieriLangConjectureProvedA.lean` | 2 | 3586 | 3523 | 62 | 0 | 1 | 211 |
| project-05 | `Statements/BombieriLangHeightsProvedC.lean` | 2 | 3586 | 3523 | 62 | 0 | 1 | 211 |
| project-05 | `Statements/EffectiveFaltingsCosetsProved.lean` | 2 | 3974 | 3911 | 62 | 0 | 1 | 214 |
| project-05 | `Statements/FueterPolyaConjectureProvedB.lean` | 2 | 4232 | 3671 | 62 | 498 | 1 | 209 |
| project-05 | `Statements/SzpiroConjectureProvedA.lean` | 3 | 4894 | 4831 | 62 | 0 | 1 | 219 |
| project-06 | `Statements/EffectiveMordellSharpProvedB.lean` | 2 | 4345 | 4282 | 62 | 0 | 1 | 216 |
| project-06 | `Statements/SerreUniformityQuestionProvedWA.lean` | 2 | 4281 | 4218 | 62 | 0 | 1 | 211 |
| project-06 | `Statements/VojtaConjectureProved.lean` | 2 | 5462 | 5398 | 62 | 0 | 2 | 226 |
| project-07 | `Statements/FueterPolyaConjectureProvedA.lean` | 2 | 3822 | 3759 | 62 | 0 | 1 | 209 |
| project-07 | `Statements/PolynomialValuesProvedA.lean` | 2 | 3822 | 3759 | 62 | 0 | 1 | 209 |
| project-07 | `Statements/PolynomialValuesProvedB.lean` | 2 | 3840 | 3777 | 62 | 0 | 1 | 210 |
| project-07 | `Statements/SerreUniformityQuestionProvedWD.lean` | 2 | 3726 | 3663 | 62 | 0 | 1 | 217 |
| project-08 | `Statements/SerreUniformityQuestionProvedWC.lean` | 2 | 3692 | 3629 | 62 | 0 | 1 | 219 |
| project-08 | `Statements/UniformMordellCountProved.lean` | 2 | 3762 | 3698 | 62 | 0 | 2 | 209 |
| project-08 | `Statements/UniformMordellCountSharpProvedM.lean` | 2 | 3761 | 3698 | 62 | 0 | 1 | 209 |
| project-09 | `Statements/BombieriLangHeightsProvedD.lean` | 2 | 4318 | 3757 | 62 | 498 | 1 | 208 |
| project-10 | `Statements/SzpiroConjectureProvedB.lean` | 2 | 4410 | 4347 | 62 | 0 | 1 | 216 |
| project-10 | `Statements/SzpiroConjectureSharpProvedQ.lean` | 2 | 4410 | 4347 | 62 | 0 | 1 | 216 |
| project-11 | `Statements/AbcInequalityRationalsProved.lean` | 2 | 3020 | 2957 | 62 | 0 | 1 | 212 |
| project-11 | `Statements/ClassGroupsAndFieldsProved.lean` | 2 | 3547 | 3484 | 62 | 0 | 1 | 215 |
| project-11 | `Statements/EffectiveRothProved.lean` | 2 | 3072 | 3009 | 62 | 0 | 1 | 216 |
| project-11 | `Statements/EffectiveSubspaceProved.lean` | 2 | 3224 | 3161 | 62 | 0 | 1 | 216 |
| project-11 | `Statements/MordellPlaneCurvesProved.lean` | 2 | 3205 | 3142 | 62 | 0 | 1 | 219 |
| project-12 | `Statements/FourTermEquationProvedA.lean` | 2 | 3304 | 3241 | 62 | 0 | 1 | 206 |
| project-13 | `Statements/AbcInequalityFieldsProved.lean` | 5 | 3766 | 3703 | 62 | 0 | 1 | 220 |
| project-13 | `Statements/AbcInequalityRelativeProvedA.lean` | 2 | 3756 | 3693 | 62 | 0 | 1 | 220 |
| project-zeros | `Statements/ArtinHolomorphyProved.lean` | 2 | 6541 | 6505 | 35 | 0 | 1 | 269 |
| project-zeros | `Statements/DedekindConjectureProvedC.lean` | 2 | 6551 | 6515 | 35 | 0 | 1 | 270 |
| project-zeros | `Statements/DedekindConjectureProvedE.lean` | 2 | 6551 | 6515 | 35 | 0 | 1 | 270 |
| project-zeros | `Statements/ExtendedRiemannHypothesisProvedB.lean` | 2 | 3858 | 3822 | 35 | 0 | 1 | 243 |
| project-zilber-pink | `Statements/ZilberPinkConjectureProvedC.lean` | 3 | 12643 | 12579 | 62 | 0 | 2 | 245 |
| project-zilber-pink | `Statements/ZilberPinkHeightsProvedC.lean` | 2 | 12650 | 12586 | 62 | 0 | 2 | 245 |
