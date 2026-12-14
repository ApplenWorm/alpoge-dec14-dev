import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w456133

variable {K : Type} [Field K]

theorem w122258 {W P : ValuationSubring K} (h : W ≤ P) {x : K} (hx : P.valuation x < 1) :
    W.valuation x < 1 :=
  (ValuationSubring.mem_nonunits_iff (A := W)).1
    ((ValuationSubring.nonunits_le_nonunits.2 h)
      ((ValuationSubring.mem_nonunits_iff (A := P)).2 hx))

theorem v093008 {P : ValuationSubring K} {x : K} (h0 : x ≠ 0) (h1 : x ∈ P) (h2 : x⁻¹ ∈ P) :
    P.valuation x = 1 := by
  have a := (P.valuation_le_one_iff x).2 h1
  have b := (P.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have hpos : 0 < P.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  exact le_antisymm a ((inv_le_one₀ hpos).1 b)

theorem w845250 {P : ValuationSubring K} {a x : K} (ha : a ∈ P) (hx : P.valuation x < 1) :
    P.valuation (a * x) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff a).2 ha)) hx

end w456133

theorem w456133 : w017642 := by
  intro hb hcg w111155 M Γ P₀ T B hB P hP W w325611 hW
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax : IsLocalRing.maximalIdeal M.O = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have w422071 : π ∈ IsLocalRing.maximalIdeal M.O := by rw [hmax]; exact Ideal.mem_span_singleton_self π
  have w190408 : Over M.F P := (hB.place P (Set.mem_insert_of_mem _ hP)).1
  have hinj : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ≠ 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have w075349 : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ∈ P ∧ (algebraMap M.O M.K a)⁻¹ ∈ P := by
    intro a _
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]
    exact ⟨w190408 _, w190408 _⟩
  have w572611 : ∀ a : M.O, a ≠ 0 → P.valuation (algebraMap M.O M.K a) = 1 := fun a ha =>
    w456133.v093008 (hinj a ha) (w075349 a ha).1 (w075349 a ha).2
  set p : M.K := algebraMap M.O M.K π with hp
  have w452736 : π ≠ 0 := hπ.ne_zero
  have hp0 : p ≠ 0 := hinj π w452736
  have hpP : p ∈ P := (w075349 π w452736).1
  have w362727 : p⁻¹ ∈ P := (w075349 π w452736).2
  have hpW : W.valuation p < 1 := hW.2 π w422071
  have w157548 : ∀ c ∈ IsLocalRing.maximalIdeal M.O, ∃ c' : M.O, c = π * c' := by
    intro c hc
    rw [hmax, Ideal.mem_span_singleton'] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, by rw [← ha, mul_comm]⟩
  have w755951 : ∀ x, P.valuation x < 1 → x ∈ W := fun x hx =>
    (W.valuation_le_one_iff x).1 (w456133.w122258 w325611 hx).le
  have germ : ∀ Q A, w214054 Γ Q A → w685947 W (A : Set M.K) →
      (∀ P' ∈ insert P₀ T, (A : Set M.K) ⊆ P' → P' = P) ∧
      (∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1) ∧
      ∀ y ∈ W, ∃ a ∈ A, P.valuation (y - a) < 1 := by
    intro Q A hA hdom
    have w456188 : ∀ x ∈ A, x ∈ W := fun x hx => hdom.1 hx
    have w261986 : (A : Set M.K) ⊆ P := fun x hx => w325611 (hdom.1 hx)
    obtain ⟨huniq, w418967⟩ := w111155 M Γ Q A (insert P₀ T) hA hB.w050328 hB.place P
      (Set.mem_insert_of_mem _ hP) w261986
    have w227398 : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) ≤ 1 := by
      intro f hf
      have : Γ.ρ f ∈ (Q : Set Γ.L) := hA.image ▸ ⟨f, hf, rfl⟩
      exact (Q.valuation_le_one_iff _).2 this
    have hunit : ∀ r (hr : r ∈ A), Q.valuation (Γ.ρ ⟨r, hA.le hr⟩) = 1 → r ≠ 0 ∧ r⁻¹ ∈ A := by
      intro r hr h1
      refine ⟨?_, hA.unit ⟨r, hA.le hr⟩ hr h1⟩
      rintro rfl
      have h0 : (⟨0, hA.le hr⟩ : Γ.V) = 0 := rfl
      rw [h0, map_zero, map_zero] at h1
      exact zero_ne_one h1
    have w127870 : ∀ b (hb : b ∈ A), Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 →
        ∃ b' ∈ A, P.valuation (b - p * b') < 1 := by
      intro b w203463 hQ
      obtain ⟨c, hc, a, w772803, ha⟩ := w418967 ⟨b, hA.le w203463⟩ w203463 hQ
      obtain ⟨c', rfl⟩ := w157548 c hc
      refine ⟨c' • a, A.smul_mem w772803 c', ?_⟩
      have e : (π * c') • a = p * (c' • a) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      have ha' : P.valuation (b - (π * c') • a) < 1 := ha
      rwa [e] at ha'
    have w447747 : ∀ b (hb : b ∈ A), W.valuation b < 1 → Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 := by
      intro b w203463 w703229
      refine lt_of_le_of_ne (w227398 _ w203463) fun h1 => ?_
      obtain ⟨h0, hinv⟩ := hunit b w203463 h1
      exact w703229.ne (w456133.v093008 h0 (w456188 b w203463) (w456188 _ hinv))
    have w331809 : ∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1 :=
      fun b hb h => w127870 b hb (w447747 b hb h)
    have w901469 : p ∈ W := (W.valuation_le_one_iff p).1 hpW.le
    have hind : ∀ k : ℕ, ∀ y ∈ W, ∀ b ∈ A, P.valuation (p ^ k * y - b) < 1 →
        ∃ a ∈ A, P.valuation (y - a) < 1 := by
      intro k
      induction k with
      | zero => intro y _ b w203463 h; exact ⟨b, w203463, by simpa using h⟩
      | succ k ih =>
        intro y hy b w203463 h
        have w703229 : W.valuation b < 1 := by
          have h1 : W.valuation (p ^ (k + 1) * y) < 1 := by
            have e : p ^ (k + 1) * y = (p ^ k * y) * p := by ring
            rw [e]
            exact w456133.w845250 (mul_mem (W.pow_mem w901469 k) hy) hpW
          have h2 := w456133.w122258 w325611 h
          have e : b = p ^ (k + 1) * y - (p ^ (k + 1) * y - b) := by ring
          rw [e]
          exact Valuation.map_sub_lt _ h1 h2
        obtain ⟨b', w777170, hb'⟩ := w331809 b w203463 w703229
        refine ih y hy b' w777170 ?_
        have e : p ^ k * y - b' = p⁻¹ * ((p ^ (k + 1) * y - b) + (b - p * b')) := by
          field_simp
          ring
        rw [e]
        exact w456133.w845250 w362727 (Valuation.map_add_lt _ h hb')
    refine ⟨huniq, w331809, ?_⟩
    intro y hy
    obtain ⟨c, hc, w970366, -⟩ := hA.w667821
    obtain ⟨hD, -, w971667⟩ := hb.w621131 M c hc
    have w758293 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := (w971667 x).1 hx
      have hx' : x = (algebraMap M.O M.K a)⁻¹ * (a • x) := by
        rw [Algebra.smul_def, inv_mul_cancel_left₀ (hinj a ha)]
      rw [hx']
      exact mul_mem (w075349 a ha).2 (w261986 (w970366 hax))
    obtain ⟨s, w599326, hs1, hsy⟩ :=
      ((hb.w380585 M.K _ hD.w535623 hD.fraction).2.2 P w758293).1 y (w325611 hy)
    obtain ⟨a1, w350689, w209659⟩ := (w971667 s).1 w599326
    obtain ⟨a2, w158765, w392060⟩ := (w971667 (s * y)).1 hsy
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w158765 hπ
    obtain ⟨s2, w344415⟩ : ∃ s2 : M.K, s2 = ((u : M.O) * a1) • s := ⟨_, rfl⟩
    have w695448 : s2 ∈ A := by rw [w344415, mul_smul]; exact A.smul_mem (w970366 w209659) _
    obtain ⟨t1, w038255⟩ : ∃ t1 : M.K, t1 = a1 • (a2 • (s * y)) := ⟨_, rfl⟩
    have w640544 : t1 ∈ A := by rw [w038255]; exact A.smul_mem (w970366 w392060) _
    have hrel : p ^ m * (s2 * y) = t1 := by
      rw [w344415, w038255, hu, hp]
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    have w890914 : P.valuation s2 = 1 := by
      rw [w344415, Algebra.smul_def, map_mul, w572611 _ (mul_ne_zero u.ne_zero w350689), one_mul]
      exact hs1
    have w636354 : ∃ (e : ℕ) (r : M.K), r ∈ A ∧ r ≠ 0 ∧ r⁻¹ ∈ A ∧
        P.valuation (s2 - p ^ e * r) < 1 := by
      by_contra hno
      have w264725 : ∀ n : ℕ, ∃ r ∈ A, P.valuation (s2 - p ^ n * r) < 1 := by
        intro n
        induction n with
        | zero => exact ⟨s2, w695448, by simp⟩
        | succ n ih =>
          obtain ⟨r, w207605, hr⟩ := ih
          rcases lt_or_eq_of_le (w227398 ⟨r, hA.le w207605⟩ w207605) with hlt | heq
          · obtain ⟨b', w777170, hb'⟩ := w127870 r w207605 hlt
            refine ⟨b', w777170, ?_⟩
            have e : s2 - p ^ (n + 1) * b' = (s2 - p ^ n * r) + p ^ n * (r - p * b') := by ring
            rw [e]
            exact Valuation.map_add_lt _ hr (w456133.w845250 (pow_mem hpP n) hb')
          · obtain ⟨h0, hinv⟩ := hunit r w207605 heq
            exact absurd ⟨n, r, w207605, h0, hinv, hr⟩ hno
      let g : A →+* P :=
        { toFun := fun a => ⟨a.1, w261986 a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      let J : Ideal A := (IsLocalRing.maximalIdeal P).comap g
      have w513829 : ∀ a : A, a ∈ J ↔ P.valuation (a : M.K) < 1 := fun a =>
        ValuationSubring.valuation_lt_one_iff P (g a)
      have : J.IsPrime := Ideal.comap_isPrime _ _
      have : IsNoetherianRing A := hA.noetherian
      let w191004 : A := algebraMap M.O A π
      have w840784 : (w191004 : M.K) = p := rfl
      let I : Ideal (A ⧸ J) := Ideal.span {Ideal.Quotient.mk J w191004}
      have hI : I ≠ ⊤ := by
        intro htop
        have h1 : (1 : A ⧸ J) ∈ I := by rw [htop]; exact Submodule.mem_top
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq, w513829] at hz
        have hz' : W.valuation ((z : M.K) * p - 1) < 1 := by
          apply w456133.w122258 w325611
          have e : ((z * w191004 - 1 : A) : M.K) = (z : M.K) * p - 1 := by
            push_cast
            rw [w840784]
          rw [← e]
          exact hz
        have w042980 : W.valuation ((z : M.K) * p) < 1 := w456133.w845250 (w456188 _ z.2) hpW
        have e : (1 : M.K) = (z : M.K) * p - ((z : M.K) * p - 1) := by ring
        have h := Valuation.map_sub_lt W.valuation w042980 hz'
        rw [← e, map_one] at h
        exact lt_irrefl _ h
      have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := I) hI
      have hmem : Ideal.Quotient.mk J ⟨s2, w695448⟩ ∈ (⊥ : Ideal (A ⧸ J)) := by
        rw [← hbot, Ideal.mem_iInf]
        intro n
        obtain ⟨r, w207605, hr⟩ := w264725 n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
        refine ⟨Ideal.Quotient.mk J ⟨r, w207605⟩, ?_⟩
        rw [← map_pow, ← map_mul, Ideal.Quotient.eq, w513829]
        have e : ((⟨r, w207605⟩ * w191004 ^ n - ⟨s2, w695448⟩ : A) : M.K) = -(s2 - p ^ n * r) := by
          push_cast
          rw [w840784]
          ring
        rw [e, Valuation.map_neg]
        exact hr
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, w513829] at hmem
      exact absurd w890914 (ne_of_lt hmem)
    obtain ⟨e, r, w207605, hr0, w889340, hr⟩ := w636354
    refine hind (m + e) y hy (t1 * r⁻¹) (mul_mem w640544 w889340) ?_
    have e' : p ^ (m + e) * y - t1 * r⁻¹ = p ^ m * y * r⁻¹ * -(s2 - p ^ e * r) := by
      rw [← hrel]
      field_simp
      ring
    rw [e']
    refine w456133.w845250 ?_ (by rw [Valuation.map_neg]; exact hr)
    exact mul_mem (mul_mem (pow_mem hpP m) (w325611 hy)) (w261986 w889340)
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨Q, A, hA, hdom⟩ := hcg M Γ W hW
    obtain ⟨-, w331809, hsurj⟩ := germ Q A hA hdom
    have w072924 : y ∈ W := (W.valuation_le_one_iff y).1 hy.le
    obtain ⟨a, w772803, ha⟩ := hsurj y w072924
    have w437021 : W.valuation a < 1 := by
      have e : a = y - (y - a) := by ring
      rw [e]
      exact Valuation.map_sub_lt _ hy (w456133.w122258 w325611 ha)
    obtain ⟨b', w777170, hb'⟩ := w331809 a w772803 w437021
    refine ⟨π, w422071, p⁻¹ * y, ?_, ?_⟩
    · have e : p⁻¹ * y = p⁻¹ * (y - a) + p⁻¹ * (a - p * b') + b' := by
        field_simp
        ring
      rw [e]
      exact add_mem (add_mem (w755951 _ (w456133.w845250 w362727 ha))
        (w755951 _ (w456133.w845250 w362727 hb'))) (hdom.1 w777170)
    · rw [Algebra.smul_def, ← hp, mul_inv_cancel_left₀ hp0]
  · intro Q A hA hdom
    obtain ⟨huniq, -, hsurj⟩ := germ Q A hA hdom
    refine ⟨fun f hf => ?_, fun y => ⟨hsurj y, ?_⟩⟩
    · obtain ⟨w118556, hfP⟩ := (hB.mem f).1 hf
      obtain ⟨a, ha, haf⟩ := hA.normal f fun P' w767106 w047232 => by
        by_cases h : P' = P₀
        · rw [h] at w047232
          have h' := huniq P₀ (Set.mem_insert _ _) w047232
          exact absurd (by rw [h']; exact hP) hB.off
        · exact hfP P' h w767106
      exact hA.w215269 f w118556 a ha haf
    · rintro ⟨a, w772803, ha⟩
      have e : y = a + (y - a) := by ring
      rw [e]
      exact add_mem (hdom.1 w772803) (w755951 _ ha)

end w439130.w285463
