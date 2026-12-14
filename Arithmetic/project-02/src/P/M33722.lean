import P.M71906

noncomputable section
namespace w439130.v240138.w235297
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false
open scoped WithZero

theorem w774655 {w : ℤᵐ⁰} (h : w ≠ 0) : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) < w := by
  refine ⟨(WithZero.log w).natAbs + 1, ?_⟩
  conv_rhs => rw [← WithZero.exp_log h]
  rw [WithZero.exp_lt_exp]
  omega

theorem w305447 (h : w090445) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [w523590 k F]
    {t : F} (ht : Transcendental k t) {S : Set (v921748 k F)} (hS : S.Finite) (α : v921748 k F → F) (w : v921748 k F → ℤᵐ⁰)
    (hα : ∀ P ∈ S, P.1 t ≤ 1 ∧ P.1 (α P) ≤ 1 ∧ w P ≠ 0) :
    ∃ y, (∀ P : v921748 k F, P.1 t ≤ 1 → P.1 y ≤ 1) ∧ ∀ P ∈ S, P.1 (y - α P) < w P := by
  lift S to Finset (v921748 k F) using hS
  choose! n hn using fun P (hP : P ∈ S) => w774655 (hα P hP).2.2
  set M : w385141 k F := ∑ P ∈ S, Finsupp.single P (n P : ℤ) with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 (Int.natCast_nonneg _)
  have w064955 (P) (hP : P ∈ S) : M P = n P := by
    simp [hM, Finsupp.finset_sum_apply, Finsupp.single_apply, hP]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * (w236986 k F : ℤ) + M.degree ≤ r := ⟨_, Int.le_natAbs⟩
  have w109557 (P : v921748 k F) (hP : P.1 t ≤ 1) : (r • (w269440 k t)⁻) P = 0 := by
    have : (w269440 k t)⁻ P = 0 := by
      change (-w269440 k t ⊔ 0) P = 0
      simpa [w042603] using (P.w866371 t).2 hP
    simp [this]
  have := w275895 ht
  have p : (1 : ℤ) ≤ finrank k⟮t⟯ F := Int.ofNat_le.2 finrank_pos
  obtain ⟨y, h1, h2⟩ := (h k F).2 (r • (w269440 k t)⁻) (r • (w269440 k t)⁻ - M) (sub_le_self _ M0) (by
    rw [map_sub, map_nsmul, w674317 ht, nsmul_eq_mul]; nlinarith) (fun P => if P ∈ S then α P else 0) (fun P => by
    by_cases hP : P ∈ S
    · simpa [hP, w109557 P (hα P hP).1, -Finsupp.coe_nsmul] using (hα P hP).2.1
    · simp [hP])
  refine ⟨y, fun P hP => by simpa [w109557 P hP, -Finsupp.coe_nsmul] using w459524.1 h1 P, fun P hP => ?_⟩
  have hP' : P ∈ S := hP
  have := h2 P
  rw [Finsupp.sub_apply, w109557 P (hα P hP).1, w064955 P hP, zero_sub, Pi.sub_apply, if_pos hP', P.1.map_sub_swap] at this
  exact this.trans_lt (hn P hP)

theorem w480998 {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F] (P : v921748 k F) {x y : F}
    (hy : P.1 y ≤ 1) (h : P.1 (x - y) < 1) : P.ev x = P.ev y := P.w362701 (by
  simpa using P.1.map_add_lt h (P.w350113 hy))

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K} [H : v479324 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : v782116 L W} {V : v005280 L W}
  {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f Q)

theorem w324956 {S : Set (v782116 L W)} (hS : S.Finite) (α : ∀ b : v782116 L W, b.1.v760515) (w : v782116 L W → ℤᵐ⁰)
    (hα : ∀ b, b.1 ∈ w037300 W f → f ∈ b.ring → b.2.1 (α b) ≤ 1 ∧ w b ≠ 0)
    (glue : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.v807956 f = b'.v807956 f → b.2.ev (α b) = b'.2.ev (α b')) :
    ∃ x ∈ w163803 W.toSubring f, ∀ b ∈ S, b.1 ∈ w037300 W f → f ∈ b.ring → b.2.1 (b.1.v040221 x - α b) < w b := by
  have key (V : v005280 L W) : ∃ y : V.v760515, V ∈ w037300 W f → (∀ P : v921748 (ResidueField W) V.v760515, P.1 (V.v040221 f) ≤ 1 → P.1 y ≤ 1) ∧
      ∀ P, (⟨V, P⟩ : v782116 L W) ∈ S ∪ ν.N → f ∈ v782116.ring ⟨V, P⟩ → P.1 (y - α ⟨V, P⟩) < min (w ⟨V, P⟩) 1 := by
    by_cases hV : V ∈ w037300 W f
    · obtain ⟨y, h1, h2⟩ := w305447 H.h.w515110 (w601184 hV)
        (S := {P | (⟨V, P⟩ : v782116 L W) ∈ S ∪ ν.N ∧ f ∈ v782116.ring ⟨V, P⟩})
        (((hS.union ν.N.finite_toSet).preimage sigma_mk_injective.injOn).subset fun _ h => h.1) (fun P => α ⟨V, P⟩)
        (fun P => min (w ⟨V, P⟩) 1) fun P hP => ⟨(w696531.1 hP.2).2, (hα ⟨V, P⟩ hV hP.2).1,
          (lt_min (zero_lt_iff.2 (hα ⟨V, P⟩ hV hP.2).2) zero_lt_one).ne'⟩
      exact ⟨y, fun _ => ⟨h1, fun P a b => h2 P ⟨a, b⟩⟩⟩
    · exact ⟨0, fun c => (hV c).elim⟩
  choose y hy using key
  have ev (b) (hb : b ∈ ν.N) (h : f ∈ b.ring) : b.2.ev (y b.1) = b.2.ev (α b) := w480998 _ (hα b (ν.on b hb) h).1
    (((hy b.1 (ν.on b hb)).2 b.2 (.inr hb) h).trans_le (min_le_right _ _))
  obtain ⟨x, hx, e⟩ := (H.h.w069986 K L W H.rat f m Q ν).1 y (fun b hb h => (hy b.1 hb).1 _ (w696531.1 h).2)
    fun b hb b' hb' h e => by
      rw [ev b hb h, ev b' hb' (w709432 ν.tr (w324472 b) (w324472 b') e h), glue b hb b' hb' h e]
  exact ⟨x, hx, fun b hb hc h => e _ hc ▸ ((hy b.1 hc).2 b.2 (.inl hb) h).trans_le (min_le_left _ _)⟩

theorem w832197 (a : W) : f - algebraMap K L a ∈ w163803 W.toSubring f := sub_mem w433468 (w264471 a.2)

theorem w114687 (hV : V ∈ w037300 W f) (a : W) : V.v040221 (f - algebraMap K L a) ≠ 0 :=
  V.w341591.2 ((v171196.2 (sub_mem hV.1 ((V.above _).2 a.2))).antisymm (hV.2 a))

theorem w602033 {a : W} (h : b.ring.valuation (f - algebraMap K L a) < 1) : f ∈ b.ring := by
  simpa using add_mem (v171196.1 h.le) (((w324472 b) _).2 a.2)

theorem w208114 (hf : Transcendental K f) (a : W) :
    {b : v782116 L W | b.1 ∈ w037300 W f ∧ b.ring.valuation (f - algebraMap K L a) < 1}.Finite := by
  refine ((w062381 (W := W) hf).biUnion fun V hV => (v926655 (k := ResidueField W) (w114687 hV a)).image
    (Sigma.mk V)).subset fun b hb => Set.mem_biUnion hb.1 ⟨b.2, (w284075.1 hb.2).2.ne, rfl⟩

include ν in
theorem w258714 (a : W) (hy : y ∈ w163803 W.toSubring f) (h : ∀ b : v782116 L W, b.1 ∈ w037300 W f →
    b.ring.valuation (f - algebraMap K L a) < 1 → b.2.1 (b.1.v040221 y) < b.2.1 (b.1.v040221 (f - algebraMap K L a))) :
    ∃ u ∈ w163803 W.toSubring f, ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ w163803 W.toSubring f,
      y = (f - algebraMap K L a) * u + algebraMap K L μ * r := by
  have ht := w832197 (f := f) a
  set t := f - algebraMap K L a
  have lt (b : v782116 L W) (hb : b.1 ∈ w037300 W f) (c : b.ring.valuation t < 1) :
      b.2.1 (b.1.v040221 y / b.1.v040221 t) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_le.trans_lt (h b hb c))]; exact h b hb c
  have eq (b : v782116 L W) (hb : b.1 ∈ w037300 W f) (hr : f ∈ b.ring) (c : ¬ b.ring.valuation t < 1) :
      b.2.1 (b.1.v040221 t) = 1 := (w957086 ν.tr hr ht).antisymm (not_lt.1 fun e => c (w284075.2 ⟨w046100 ν.tr hb ht, e⟩))
  obtain ⟨u, hu, e⟩ := (H.h.w069986 K L W H.rat f m Q ν).1 (fun V => V.v040221 y / V.v040221 t) (fun b hb hr => by
    by_cases c : b.ring.valuation t < 1
    · exact (lt b hb c).le
    · rw [map_div₀, eq b hb hr c, div_one]; exact w957086 ν.tr hr hy) fun b hb b' hb' hr e => by
    by_cases c : b.ring.valuation t < 1
    · have h1 := lt b (ν.on b hb) c
      have h2 := lt b' (ν.on b' hb') (w564741 ν.tr (w324472 b) (w324472 b') e
        (w041859 ν.tr (w324472 b) hr ht) c)
      rw [(b.2.w406644 h1.le).2 h1, (b'.2.w406644 h2.le).2 h2]
    · exact w108987 ν.tr hr e hy ht (eq b (ν.on b hb) hr c)
  obtain ⟨μ, hμ, r, hr, e'⟩ := w184661 ν.tr (sub_mem hy (mul_mem ht hu)) fun V hV => by
    rw [V.w286203 (w046100 ν.tr hV hy) (w046100 ν.tr hV (mul_mem ht hu)), V.w574632 (w046100 ν.tr hV ht) (w046100 ν.tr hV hu),
      e V hV, mul_div_cancel₀ _ (w114687 hV a), sub_self]
  exact ⟨u, hu, μ, hμ, r, hr, by rw [← e']; ring⟩

end w439130.v240138.w235297
