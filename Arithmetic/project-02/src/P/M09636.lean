module
public import P.M91613
public import P.M73066
public import P.M87562
public import P.M06773
public import P.M80869
public import P.M00097
public import P.M79188
public import P.M00253

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial IsDedekindDomain w439130.V w439130.V.w618655 w793169 w515944

namespace w515944

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.w126505 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem w631821 (hL : v074912.v602443 G) (hG : w767388 G) (hΦ : Φ.w534570 g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) {u₀ : K} (w407711 : w854558 (G^[2] g) (w970900 c U ξ T) u₀)
    (t : Fin (r + 2)) : w854558 (G^[2] g) (w970900 c U ξ T) (w223371 ξ b β u₀ t) := by
  refine Fin.cases ?_ (fun l => ?_) t
  · simpa [w223371] using w407711
  · simpa [w223371] using (w460405 hL hG hΦ hb β l).2

private theorem w341229 {x y C : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ≤ C * y) (hC : 0 < C) :
    Real.log x ≤ Real.log C + Real.log y := by
  have hy' : 0 < y := by
    rcases hy.lt_or_eq with hy' | hy'
    · exact hy'
    · rw [← hy', mul_zero] at h; linarith
  rw [← Real.log_mul hC.ne' hy'.ne']
  exact Real.log_le_log hx h

end w515944

set_option maxHeartbeats 1000000 in
theorem w724800 : w515944 := by
  intro G G' w513829 hT g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ F _ _ z hz a b
  classical
  have hG : w767388 G := w513829.1
  have hL : v074912.v602443 G := hT.1
  obtain ⟨s, hs⟩ := hΦ.2.2.2.1
  have w605702 := w023904 s Φ.e hs
  have hn : Φ.n ≤ g := by
    have h1 := Φ.independent.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1
    have := hΦ.2.1
    omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have w221015 : ∀ {i : ℕ} {x : K}, i ≤ 99 → w854558 (G^[i] g) (w970900 c U ξ T) x →
      x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) := fun hi hx => hz _ (w968506 hx (w967015 w513829 hi g))
  have hg2 : g ≤ G^[2] g := w496146 hG (i := 0) (by norm_num) le_rfl
  have w938824 : ξ o = 1 := Φ.w821796.2.1
  have w122053 : ω.Λ o = ∅ := Φ.w821796.1
  have w884877 : z.val (ξ o) = 1 := by rw [w938824, w793169.v511997]
  have w970366 : ∀ j, algebraMap k K (c j) ∈ z.A := fun j => (w221015 (i := 0) (by norm_num) (w319448 hΦ j)).1
  have w892859 : ∀ l, ξ l ∈ z.A := fun l => (w221015 (i := 0) (by norm_num) (w731864 hΦ l)).1
  have w207605 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A := fun b l hb =>
    (w221015 (i := 2) (by norm_num) (w460405 hL hG hΦ hb (fun _ => false) l).1).1
  have w817069 : ∀ u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K,
      (∀ b β, ξ b ≠ 0 → w854558 (G^[2] g) (w970900 c U ξ T) (u₀ b β)) →
      ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 → w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)) ∈ z.A := by
    intro u₀ w407711 b β τ hb
    have h := w156171 hL hG hΦ hg2 _ fun m => w631821 hL hG hΦ hb β (w407711 b β hb) (τ m)
    rw [← Function.iterate_add_apply] at h
    exact (w221015 (by norm_num) h).1
  obtain ⟨w351976, w314780⟩ := w664392 (G := G) hG hΦ
  haveI : Fintype (w206550 g Φ c U T) := Fintype.ofFinite _
  have w004919 : ∀ β : w206550 g Φ c U T, Φ.D β.1.2 β.1.1 / β.1.1 ∈ z.A := fun β =>
    (w221015 (i := 3) (by norm_num) (w601945 hL hG hΦ le_rfl β.2.1 β.1.2).2).1
  have w598513 : ∀ β : w206550 g Φ c U T, z.val β.1.1 ≠ 0 := fun β =>
    (w221015 (i := 0) (by norm_num) β.2.1).2 fun h => β.2.2 (by rw [h, map_zero])
  set src : Fin (r + 1) → (Fin (r + 1) → Bool) → Option (w206550 g Φ c U T) → K :=
    fun b β p => p.elim (w185648 ξ b β o) fun p => p.1.1 with hsrc
  have w432602 : ∀ b β p, ξ b ≠ 0 → w854558 (G^[2] g) (w970900 c U ξ T) (src b β p) := by
    intro b β p hb
    rcases p with _ | p
    · exact (w460405 hL hG hΦ hb β o).2
    · exact w968506 p.2.1 hg2
  set w626597 : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (w206550 g Φ c U T) →
      Fin Φ.n → K := fun f m => w223371 ξ f.1 f.2.1 (src f.1 f.2.1 f.2.2.2) (f.2.2.1 m) with w926564
  have w784806 : ∀ f, ξ f.1 ≠ 0 → ∀ m, w854558 (G^[2] g) (w970900 c U ξ T) (w626597 f m) := fun f hb m =>
    w631821 hL hG hΦ hb f.2.1 (w432602 _ _ _ hb) _
  let Y := {f : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (w206550 g Φ c U T) //
    ξ f.1 ≠ 0 ∧ w432388 Φ (w626597 f) ≠ 0}
  have w485231 : Fintype.card Y ≤ G^[20] g := by
    refine (Fintype.card_subtype_le _).trans ?_
    have hP : Fintype.card (w206550 g Φ c U T) ≤ G^[3] g := by rw [← Nat.card_eq_fintype_card]; exact w314780
    have h := w717705 hG hr hn hP
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
    calc _ = (r + 1) * 2 ^ (r + 1) * (r + 2) ^ Φ.n * (Fintype.card (w206550 g Φ c U T) + 1) := by ring
      _ ≤ _ := h
  have hyA : ∀ f : Y, ∀ m, z.val (w626597 f.1 m) ≠ 0 := fun f m =>
    (w221015 (i := 2) (by norm_num) (w784806 f.1 f.2.1 m)).2 fun h0 => f.2.2 (by
      unfold w432388
      exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0])
  have w617340 := w912354 w513829 hT hΦ (Y := Y) (fun f => w626597 f.1) w485231
    (fun f m => w968506 (w784806 f.1 f.2.1 m) (w496146 hG (by norm_num) le_rfl))
    (fun f => f.2.2) z hz
  set ν : AbsoluteValue F ℝ → ℝ := fun w => w789654 w fun j => z.val (algebraMap k K (c j)) with hν
  have w563615 : ∀ w, 1 ≤ ν w := fun w => w115820 w _
  have w950635 : ∀ v : InfinitePlace F, ∃ f : Y,
      Real.log (v ((fun β : Option (w206550 g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) ≤
        Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) + Real.log (v (z.val (w432388 Φ (w626597 f.1)))) := by
    intro v
    have hK : 0 < (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n :=
      pow_pos (mul_pos (mul_pos (by positivity) (by positivity)) (pow_pos (by linarith [w563615 v.1]) _)) _
    have key : ∀ (q : K) (p : Option (w206550 g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        w111519 Φ (v918387 s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ f : Y, v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n * v (z.val (w432388 Φ (w626597 f.1))) := by
      intro q p J hq w467187 w190203
      obtain ⟨b', β', τ, hb', hle⟩ := w484971 hρ Φ s c g hΦ.2.2.1 z w970366 w892859 w207605 q _ J hq w467187
        (w817069 _ fun b β hb => w432602 b β p hb) v
      have w632629 : w432388 Φ (fun m => w223371 ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, w793169.v767216, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 w190203)) hle
      exact ⟨⟨(b', β', τ, p), hb', w632629⟩, hle⟩
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, w713276⟩ := hc
      obtain ⟨f, hf⟩ := key _ (some β) _ (w638483 hρ Φ (v918387 s) w605702 β.1.1 β.1.2) (w004919 β) w713276
      refine ⟨f, ?_⟩
      simp only [hβ, Option.elim]
      exact w341229 (InfinitePlace.pos_iff.2 w713276) (apply_nonneg v _) hf hK
    · have w823810 : Real.log (v ((fun β : Option (w206550 g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [h0]
      obtain ⟨f, hf⟩ := key 1 none Fin.succ (w560938 hρ Φ (v918387 s) w605702 _) (one_mem _)
        (by rw [w793169.v511997]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [w823810]
      rw [w793169.v511997, map_one] at hf
      have := w341229 one_pos (apply_nonneg v _) hf hK
      rwa [Real.log_one] at this
  have w595136 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have w362648 : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := w595136 w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  set w497977 : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have w617162 : ∀ w : FinitePlace F, ∃ f : Y,
      Real.log (w ((fun β : Option (w206550 g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) -
          (if ∃ t, w ((fun (β : Option (w206550 g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1
            then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        Real.log (ν w.1 ^ (g * Φ.n)) + (Real.log (w (z.val (w432388 Φ (w626597 f.1)))) -
          (if ∃ t, w (z.val (w626597 f.1 t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if w497977 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have hK : 0 < ν w.1 ^ (g * Φ.n) := pow_pos (by linarith [w563615 w.1]) _
    have key : ∀ (q : K) (p : Option (w206550 g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        w111519 Φ (v918387 s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ (f : Y) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (w626597 f.1 m)) ≠ 1 → w (z.val (src b' β' p)) ≠ 1 ∨ w497977 w) ∧
          (∀ l, w (z.val (w185648 ξ b' β' l)) ≠ 1 → w497977 w) ∧
          Real.log (w (z.val q)) ≤ Real.log (ν w.1 ^ (g * Φ.n)) + Real.log (w (z.val (w432388 Φ (w626597 f.1)))) := by
      intro q p J hq w467187 w190203
      obtain ⟨b', β', τ, hb', hle, hunit⟩ := w614010 hρ Φ s c g hΦ.2.2.1 z w970366 w892859 w207605 q _ J hq
        w467187 (w817069 _ fun b β hb => w432602 b β p hb) w
      have w363424 : 0 < w (z.val q) := FinitePlace.pos_iff.2 w190203
      have w632629 : w432388 Φ (fun m => w223371 ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, w793169.v767216, map_zero, mul_zero] at hle
        linarith
      refine ⟨⟨(b', β', τ, p), hb', w632629⟩, b', β', fun m hm => ?_, hunit,
        w341229 w363424 (apply_nonneg w _) hle hK⟩
      rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
      · refine Or.inl ?_
        have hm' : w (z.val (w223371 ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [w223371] using hm'
      · refine Or.inr (hunit l ?_)
        have hm' : w (z.val (w223371 ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [w223371] using hm'
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, w713276⟩ := hc
      obtain ⟨f, b', β', w934459, -, w463900⟩ :=
        key _ (some β) _ (w638483 hρ Φ (v918387 s) w605702 β.1.1 β.1.2) (w004919 β) w713276
      refine ⟨f, ?_⟩
      have hp := w362648 w (∃ t, w (z.val (w626597 f.1 t)) ≠ 1) (∃ t : Unit, w (z.val β.1.1) ≠ 1) (w497977 w)
        (fun ⟨m, hm⟩ => (w934459 m hm).imp (fun h => ⟨(), h⟩) id)
      simp only [hβ, Option.elim]
      linarith
    · have w823810 : Real.log (w ((fun β : Option (w206550 g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [h0]
      obtain ⟨f, b', β', w934459, w520452, w463900⟩ := key 1 none Fin.succ (w560938 hρ Φ (v918387 s) w605702 _)
        (one_mem _) (by rw [w793169.v511997]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [w793169.v511997, map_one, Real.log_one] at w463900
      have hp := w362648 w (∃ t, w (z.val (w626597 f.1 t)) ≠ 1) False (w497977 w) (fun ⟨m, hm⟩ => by
        rcases w934459 m hm with h | h
        · exact Or.inr (w520452 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w ((fun (β : Option (w206550 g Φ c U T)) (_ : Unit) =>
          β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact w595136 w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [w823810]
      linarith
  choose a' ha' using w950635
  choose b' hb' using w617162
  have w576926 : ∀ (β : Option (w206550 g Φ c U T)) (t : Unit),
      (fun (β : Option (w206550 g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) β t ≠ 0 := by
    rintro (_ | β) t
    · simp
    · simpa using w598513 β
  have w760883 : (Function.support fun w : FinitePlace F => Real.log (ν w.1)).Finite := by
    have hfin : (⋃ j, {w : FinitePlace F | 1 < w (z.val (algebraMap k K (c j)))}).Finite := by
      refine Set.finite_iUnion fun j => ?_
      by_cases hj : z.val (algebraMap k K (c j)) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (algebraMap k K (c j))) := hw
        rw [hj, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hj).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    by_contra hnot
    apply hw
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
    have h1 : ν w.1 = 1 := Finset.prod_eq_one fun j _ => max_eq_left (hnot j)
    simp [h1]
  have w452133 : (Function.support fun w : FinitePlace F => Real.log (ν w.1 ^ (g * Φ.n))).Finite :=
    w760883.subset fun w hw h0 => hw (by
      show Real.log (ν w.1 ^ (g * Φ.n)) = 0
      rw [Real.log_pow, show Real.log (ν w.1) = 0 from h0, mul_zero])
  have w732554 : {w | w497977 w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o w122053
    rw [w884877, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := w167799
    (fun β : Option (w206550 g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))
    (fun (β : Option (w206550 g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b
    (fun f : Y => z.val (w432388 Φ (w626597 f.1))) (fun f m => z.val (w626597 f.1 m)) a' b' w576926 hyA
    (fun v => Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n)) (fun w => Real.log (ν w.1 ^ (g * Φ.n)))
    w452133 w497977 w732554 ha' (fun w => by convert hb' w)
  have w737560 := w617340 a' b'
  have w700477 := w782690.w198793 ω (fun l => z.val (ξ l)) o w884877 w122053 w497977 fun w h => h
  have w022212 : 0 ≤ ω.w166049 (fun l => z.val (ξ l)) := by
    have h := w782690.w198793 ω (fun l => z.val (ξ l)) o w884877 w122053 (fun _ => False)
      fun w h => h.elim
    simpa using h
  set C₀ : ℝ := Real.log ((r : ℝ) + 2) + g * Real.log 2 with hC₀
  have w220495 : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      (v.mult : ℝ) * (Φ.n * C₀) + (Φ.n * g) * ((v.mult : ℝ) * Real.log (ν v.1)) := by
    intro v
    have w221587 : ν v.1 ≠ 0 := by linarith [w563615 v.1]
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ w221587), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, hC₀]
    ring
  have w930635 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      finrank ℚ F * (Φ.n * C₀) + (Φ.n * g) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) := by
    rw [Finset.sum_congr rfl fun v _ => w220495 v, Finset.sum_add_distrib, w658724, ← Finset.mul_sum]
  have w594884 : ∑ᶠ w : FinitePlace F, Real.log (ν w.1 ^ (g * Φ.n)) =
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) := by
    simp_rw [Real.log_pow]
    rw [mul_finsum]
    push_cast
    rfl
  set Hc : ℝ := ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) with w069535
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) + ∑ᶠ w : FinitePlace F, Real.log (ν w.1) =
      Hc := w134139 (F := F) fun j => z.val (algebraMap k K (c j))
  have w534096 : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h4 : (4 * (Φ.n * g) : ℝ) ≤ G' g := by
    exact_mod_cast (w121140 hG hn).trans (w967015 w513829 (i := 5) (by norm_num) g)
  have w839725 : (1 : ℝ) ≤ G' g := by
    have h : g ≤ G' g := w967015 w513829 (i := 0) (by norm_num) g
    have : 1 ≤ G' g := by omega
    exact_mod_cast this
  have w795580 : (2 * (finrank ℚ F * (Φ.n * (g + 1 + g))) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast (w503642 hG hn (d := finrank ℚ F)).trans
      (w967015 w513829 (i := 8) (by norm_num) _)
  have w514439 : C₀ ≤ g + 1 + g := by
    have h1 : Real.log ((r : ℝ) + 2) ≤ r + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r + 2 by positivity); linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hr' : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr
    have h3 : (g : ℝ) * Real.log 2 ≤ g := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    rw [hC₀]; linarith
  have w831488 := w466381 F
  have w385885 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ G' (g + finrank ℚ F) / 2 * (1 + Real.log |(discr F : ℝ)|) := by
    have w819175 : 0 ≤ C₀ := by
      rw [hC₀]
      have := Real.log_nonneg (show (1 : ℝ) ≤ r + 2 by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity
    have e1 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ finrank ℚ F * (Φ.n * (g + 1 + g)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left w514439 (Nat.cast_nonneg _)
    have e2 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith
  have w800114 : (Φ.n * g : ℝ) * Hc ≤ G' g / 4 * Hc := by
    apply mul_le_mul_of_nonneg_right _ w534096
    linarith
  have w669820 : ω.w166049 (fun l => z.val (ξ l)) ≤ G' g * ω.w166049 (fun l => z.val (ξ l)) := by
    nlinarith
  have w779249 : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  unfold w473788.w496685
  rw [w930635, w594884] at hcmp
  have w257099 : (Φ.n * g : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) = (Φ.n * g) * Hc := by
    rw [← hsum]; ring
  nlinarith


end w387988.w430892
