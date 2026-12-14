import P.M55739

namespace w439130.w705092.w374723
open w439130.V w439130.V.w618655 w439130.V.w214750

structure v483322 (G : ℕ → ℕ) : Prop where
  good : w767388 G
  pole : w850248.w657585
  dual : w850248.w248227
  ext : w850248.w469660
  w973454 : v875870.w604267.w651519
  w269525 : w843843
  w205107 : w780792
  w816557 : w739132
  w574986 : w726879
  conductor : v215566
  lift : w728494
  etale : w955944
  count : w874488.w919304
  w727006 : w855058 G^[99 ^ 0] v074912.v602443
  w810432 : w855058 G^[99 ^ 0] w242247
  w464224 : w855058 G^[99 ^ 0] v074912.w068381
  generator : w855058 G^[99 ^ 0] v717933
  w340776 : w855058 G^[99 ^ 0] w196431
  w050415 : w855058 G^[99 ^ 0] v240138
  w363672 : w855058 (w126701 G)^[99 ^ 0] v518328.w281902
  model : w855058 (w126701 G)^[99 ^ 0] w329409.w363371

structure w836271 : Prop where
  w504398 : w210280
  w585214 : w834440
  w614217 : w975987
  power : w775232
  w210231 : w985275
  denominator : w831906
  w146028 : w620345
  w407694 : w516454
  w203784 : w410125
  w229215 : w214609
  cut : w574815
  w686918 : w670883
  round : w863332
  w887259 : w074221
  step : w946554
  shrink : w833459
  w306961 : w269050
  w096531 : w350537
  w691511 : w631774
  w897123 : w377882
  points : w739491
  w820305 : w378288

structure w175802 : Prop where
  size : w771819
  w803124 : w235739
  w381272 : w632055
  divisors : w243632
  integers : w555090
  complex : w447924
  w650253 : w076726
  monic : w916510
  w273796 : w068301
  w113556 : w534528
  w314168 : w467741
  canonical : w998304
  powers : w798426

variable {G : ℕ → ℕ}

theorem w139528 (t : v483322 G) (p : w836271) (w382262 : w079098) :
    w855058 (w126701 (w126701 (w126701 (w126701 G))))^[99 ^ 1] w721346 := by
  have h₀ := t.good
  have h₁ := h₀.w126701
  have h₂ := h₁.w126701
  have h₃ := h₂.w126701
  have h₄ := h₃.w126701
  have pl := p.w504398 t.w269525 t.w205107 t.w816557
  have ul := h₀.w858901 0 fun _ h => p.w210231 t.conductor _ _ h (t.w727006.at h₀ 0) (t.generator.at h₀ 0)
  have w603763 := h₀.w858901 0 fun _ h => p.w146028 t.pole _ _ h (t.w727006.at h₀ 0) (t.generator.at h₀ 0)
  have fs := h₀.w858901 1 fun _ h =>
    p.w407694 pl _ _ h (t.w727006.at h₀ 1) (p.denominator t.pole pl _ (ul.at h₀ 1)) (w603763.at h₀ 1)
  have w144888 := h₀.w858901 0 fun _ h => p.cut _ _ h (t.w727006.at h₀ 0)
  have w723876 := h₀.w858901 0 fun _ h => p.round t.w816557 (p.w585214 t.w574986) _ _ h (t.w727006.at h₀ 0)
    (t.w340776.at h₀ 0) (t.w050415.at h₀ 0)
  have l₁ := t.w727006.next h₀
  have sf := h₁.w858901 0 fun _ h => p.w203784 t.dual t.ext t.w973454 _ _ h (l₁.at h₁ 0)
    ((t.w810432.next h₀).at h₁ 0) (t.w363672.at h₁ 0) (t.model.at h₁ 0)
  have lw := h₁.w858901 1 fun _ h => p.w686918 _ _ h (l₁.at h₁ 1) ((t.w810432.next h₀).at h₁ 1) (sf.at h₁ 1)
    (p.w229215 t.pole _ ((t.w464224.next h₀).at h₁ 1))
  have rw := h₁.w049585 fun _ h => p.w887259 _ _ h ((w723876.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.w858901 0 fun _ h => p.step _ _ h (l₂.at h₂ 0) (((w144888.next h₀).next h₁).at h₂ 0)
    ((lw.next h₁).at h₂ 0) (rw.at h₂ 0)
  have sh := h₃.w049585 fun _ h => p.shrink _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.w858901 0 fun _ h => p.w306961 w382262 (p.power (p.w614217 t.w205107 t.dual t.ext)) _ _ h
    (((l₂.next h₂).next h₃).at h₄ 0) (((((fs.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (sh.at h₄ 0)

theorem w592152 (t : v483322 G) (p : w836271) (w903181 : v746865.w920195) {G₀ H : ℕ → ℕ} (h₀ : w767388 H)
    (w797214 : ∀ b, G₀ b ≤ H b) (le : ∀ b, G b ≤ H b) (small : w855058 H^[99 ^ 1] w721346) :
    (w534333.w622430 G₀ → w855058 (w126701 (w126701 H))^[99 ^ 1] (v534810 w714344)) ∧
      (w014328 G₀ → w855058 (w126701 (w126701 H))^[99 ^ 1] (v534810 fun d _ => w443868 d)) := by
  have h₁ := h₀.w126701
  have w727006 : w855058 H^[99 ^ 0] v074912.v602443 := fun _ h => t.w727006 _ fun b => (le b).trans (h b)
  have w412269 := p.w096531 t.count w903181 G₀ _ _ (fun b => (w797214 b).trans (h₀.w991492 (Nat.zero_le 1) b))
    (h₀.w059522 1 (h₀.w111181 (by norm_num))) (w727006.at h₀ 1) (small.at h₀ 1)
  have de := p.w691511 t.lift t.etale t.dual t.ext _ h₁ ((w727006.next h₀).at h₁ 0)
  exact ⟨fun v => h₁.w126701.w858901 0 fun _ h => p.points w903181 p.w897123 _ _ _ h₁ h de (w412269.1 v),
    fun v => h₁.w126701.w858901 0 fun _ h => p.w820305 w903181 p.w897123 _ _ _ h₁ h de (w412269.2 v)⟩

theorem w948289 (s : w175802) (w161648 : w897473.w859600) (lower : w897473.w259223) (h₀ : w767388 G)
    (w613781 : w855058 G^[99 ^ 1] (v534810 w714344)) : w855058 (w126701 G) (v534810 w673823) := by
  have up : ∀ {P Q} (i : ℕ), w073180 P Q → w855058 G^[99 ^ i] (v534810 P) → w855058 G^[99 ^ (i + 1)] (v534810 Q) :=
    fun i y f => h₀.w858901 i fun _ h => y _ _ h (f.at h₀ i le_rfl)
  have w845117 := up 1 s.divisors w613781
  have w293545 := up 3 s.w650253 (up 2 s.complex w845117)
  have w627172 := up 4 (s.w113556 s.size s.w803124) w293545
  have w456816 := up 5 (s.w314168 s.size s.w381272) w627172
  intro G' h g d hd
  exact ⟨w613781.next h₀ (by norm_num) G' h g d hd, w845117.next h₀ (by norm_num) G' h g d hd,
    (up 1 s.integers w613781).next h₀ (by norm_num) G' h g d hd, w293545.next h₀ (by norm_num) G' h g d hd,
    (up 4 s.monic w293545).next h₀ (by norm_num) G' h g d hd, (up 4 (s.w273796 s.size) w293545).next h₀ (by norm_num) G' h g d hd,
    (up 2 (s.canonical w161648 lower) w845117).next h₀ (by norm_num) G' h g d hd, fun h₃ =>
      ⟨w627172.next h₀ (by norm_num) G' h g d hd h₃, w456816.next h₀ (by norm_num) G' h g d hd h₃,
        (up 6 s.powers w456816).next h₀ (by norm_num) G' h g d hd h₃⟩⟩

end w439130.w705092.w374723
