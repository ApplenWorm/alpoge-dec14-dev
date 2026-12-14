import P.M78522
import P.M64048

noncomputable section
namespace w439130.v240138.w391727
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L] {m : ℕ}
  {Q : Fin m → v921748 K L} {R : Subring K} {c : w289150 K L m}

omit [IsAlgClosed K] [CharZero K] [w523590 K L] in
theorem w624591 {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hφ : c.φ ∈ S) (hz : c.z ∈ S)
    (hh : (c.val c.h)⁻¹ ∈ S) : c.ring R ≤ S := w199476.2 ⟨hc, by rintro _ (rfl | rfl | rfl) <;> assumption⟩

omit [IsAlgClosed K] [CharZero K] [w523590 K L] in
theorem w987543 : c.φ ∈ c.ring R ∧ c.z ∈ c.ring R ∧ (c.val c.h)⁻¹ ∈ c.ring R :=
  ⟨w551681 (by simp), w551681 (by simp), w551681 (by simp)⟩

theorem w791210 (h : w819056) (g : c.w767388 R Q) {y : L} (hy : y ∈ c.ring R) :
    ∃ (n : ℕ) (p : K[X][Y]), (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = c.val c.h ^ n * y := by
  obtain ⟨-, -, h₁, h₂, -⟩ := h K L m Q R c g
  obtain ⟨n, hn⟩ := (h₂ y).1 hy
  obtain ⟨p, -, hp⟩ := (h₁ _).1 hn
  exact ⟨n, p, hp⟩

omit [CharZero K] in
theorem w718779 (A : Subring L) (hc : ∀ a, algebraMap K L a ∈ A) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : v921748 K L, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : L) < 1 :=
  w990304 ⟨A.toSubsemiring, hc⟩ I h0 h1

theorem w334536 (h : w369088) (g : c.w767388 ⊤ Q) (le : w163803 (⊤ : Subring K) c.φ ≤ c.ring ⊤) :
    c.w755449 ⊤ := by
  by_contra n
  have hc : ∀ a, algebraMap K L a ∈ c.ring ⊤ := fun a => w394308 trivial
  have mem : ∀ p, c.val p ∈ c.ring ⊤ := fun p =>
    w510790 (R := ⊤) (fun a _ => hc a) w987543.1 w987543.2.1 fun _ _ => trivial
  obtain ⟨h₁, h₂, -⟩ := h.w005433 K L m Q ⊤ c g
  obtain ⟨P, hP, hI⟩ := w718779 (c.ring ⊤) hc (Ideal.span {⟨_, mem (v608009 c.G)⟩, ⟨_, mem (derivative c.G)⟩})
    (fun e => h₂ (congrArg Subtype.val (Ideal.span_eq_bot.1 e ⟨_, mem (derivative c.G)⟩ (by simp)))) fun e => by
      obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 e)
      exact n ⟨a, a.2, b, b.2, congrArg Subtype.val e⟩
  have hφ := hP _ w987543.1
  refine w817012 P hφ (hP _ w987543.2.1) g.tr h₁ (fun y hy => ?_)
    (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp))) (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp)))
  obtain ⟨w, e, hw⟩ := w876982 g.tr P hφ hy
  have cl := (h.closure K L ⊤ (fun _ => trivial) c.φ g.tr).2.2.2.1
  obtain ⟨n, q, -, hq⟩ := w791210 h.w005433 g (le ((cl w).2 fun P l => (hw P l).1))
  obtain ⟨n', p, -, hp⟩ := w791210 h.w005433 g (le ((cl _).2 fun P l => (hw P l).2))
  have u : P.1 (c.val c.h) = 1 := le_antisymm (hP _ (mem _)) (by
    have := hP _ w987543.2.2
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at this)
  unfold w289150.val at *
  exact ⟨c.h ^ n * p, c.h ^ n' * q, by simp only [map_mul, map_pow, hq, u, e, one_pow, mul_one],
    by simp only [map_mul, map_pow, hq, hp]; ring⟩

variable {W : ValuationSubring K} (V : v005280 L W)

omit [IsAlgClosed K] [CharZero K] [w523590 K L] in
def w987124 {S : Subring L} (h : S ≤ V.V.toSubring) : S →+* V.v760515 :=
  (residue V.V).comp (S.subtype.codRestrict V.V fun a => h a.2)

omit [IsAlgClosed K] [CharZero K] [w523590 K L] in
theorem w167915 {S : Subring L} (h : S ≤ V.V.toSubring) (a : S) : w987124 V h a = V.v040221 a :=
  (V.w201312 (h a.2)).symm

theorem w083515 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : x ∈ U) :
    U.valuation x = 1 ↔ ¬ U.valuation x < 1 := by rw [not_lt, ((U.valuation_le_one_iff x).2 h).ge_iff_eq]

theorem w983392 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : U.valuation x = 1) : x⁻¹ ∈ U :=
  (U.valuation_le_one_iff _).1 (by simp [h])

theorem v666667 (h : w369088) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hV : V ∈ w037300 W φ)
    (cs : Finset (w289150 K L m)) (hc : ∀ c ∈ cs, c.φ = φ ∧ c.w767388 W.toSubring Q ∧ c.z ∈ w163803 W.toSubring φ ∧
      w163803 W.toSubring φ ≤ c.ring W.toSubring ∧ c.w755449 W.toSubring) (β : w289150 K L m → L)
    (hβ : ∀ c, β c ∈ w163803 W.toSubring φ) (sum : ∑ c ∈ cs, β c * c.val c.h = 1) {y : V.v760515}
    (hy : y ∈ w163803 (⊤ : Subring (ResidueField W)) (V.v040221 φ)) : ∃ y' ∈ w163803 W.toSubring φ, V.v040221 y' = y := by
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, tr⟩ := hb V
  have le : w163803 W.toSubring φ ≤ V.V.toSubring := w528226 (fun a ha => (V.above a).2 ha) hV.1
  set A := (w987124 V le).range
  have w636913 : ∀ a, a ∈ A ↔ ∃ y' ∈ w163803 W.toSubring φ, V.v040221 y' = a := fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, b.2, by rw [← e, w167915]⟩, fun ⟨b, m, e⟩ => ⟨⟨b, m⟩, by rw [← e, w167915]⟩⟩
  have w365380 : ∀ {a}, a ∈ w163803 W.toSubring φ → V.v040221 a ∈ A := fun m => (w636913 _).2 ⟨_, m, rfl⟩
  have w010438 : ∀ a ∈ W.toSubring, algebraMap K L a ∈ w163803 W.toSubring φ := fun a m => w422261 (w394308 m)
  have w425399 : φ ∈ w163803 W.toSubring φ := w422261 (w551681 rfl)
  have w929975 : ∀ a, algebraMap (ResidueField W) V.v760515 a ∈ A := fun a => by
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact V.w369072 a ▸ w365380 (w010438 a a.2)
  obtain ⟨y, hyV, rfl⟩ := V.w032077 y
  obtain ⟨s, hs, s1, hsy⟩ := (h.closure K L W hW φ (tr φ hV).1).2.2.2.2.2.2.2.1 V hV y hyV
  have s0 := V.w341591.2 s1
  rw [← w636913]
  by_contra n
  let I : Ideal A :=
    { carrier := {a | a.1 * V.v040221 y ∈ A}
      add_mem' := fun a b => by simpa [add_mul] using add_mem a b
      zero_mem' := by simp
      smul_mem' := fun a b e => by simpa [mul_assoc] using mul_mem a.2 e }
  obtain ⟨P, hP, hI⟩ := w718779 A w929975 I (fun e => by
    have : (⟨_, w365380 hs⟩ : A) ∈ I := show V.v040221 s * V.v040221 y ∈ A from V.w574632 (le hs) hyV ▸ w365380 hsy
    rw [e] at this
    exact s0 (congrArg Subtype.val this)) fun e => n (by
      have : (1 : A).1 * V.v040221 y ∈ A := (Ideal.eq_top_iff_one _).1 e
      simpa using this)
  obtain ⟨w085426, hU⟩ := hb' ⟨V, P⟩
  set U := v782116.ring ⟨V, P⟩
  have w013148 : w163803 W.toSubring φ ≤ U.toSubring := fun a m => (hU a).2.1.2 ⟨le m, hP _ (w365380 m)⟩
  have lt : ∀ a ∈ U, ∀ b, U.valuation b < 1 → U.valuation (a * b) < 1 := fun a m b l => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff a).2 m)).trans_lt l
  have one : ∀ a ∈ w163803 W.toSubring φ, ¬ U.valuation a < 1 → P.1 (V.v040221 a) = 1 := fun a m l =>
    (hP _ (w365380 m)).eq_of_not_lt fun e => l ((hU a).2.2.2 ⟨le m, e⟩)
  obtain ⟨c, m, hh⟩ : ∃ c ∈ cs, ¬ U.valuation (c.val c.h) < 1 := by
    by_contra! e
    have := U.valuation.map_sum_lt one_ne_zero fun c m => lt _ (w013148 (hβ c)) _ (e c m)
    simp [sum] at this
  obtain ⟨rfl, g, w332852, lc, a, ha, b, hb, w942729⟩ := hc c m
  have hB : c.val c.h ∈ w163803 W.toSubring c.φ := w510790 w010438 w425399 w332852 fun i j => (g.coeff i j).2
  have w441057 : c.ring W.toSubring ≤ U.toSubring := w624591 (fun a m => w013148 (w010438 a m)) (w013148 w425399) (w013148 w332852)
    (w983392 U ((w083515 U (w013148 hB)).2 hh))
  obtain ⟨G, hG⟩ := w811162 c.G fun i j => (g.coeff i j).1
  have w830936 := fun p => (w426850 V (le w425399) (le w332852) p).2
  have w617146 : ∀ p : W[X][Y], c.val (p.map (mapRingHom W.subtype)) ∈ w163803 W.toSubring c.φ := fun p =>
    w510790 w010438 w425399 w332852 fun i j => by simp
  have t' := (mv _).1 hV
  have : V.v040221 (s * y) / V.v040221 s ∈ w882759 A P := by
    refine w832112 P A hP w929975 (w365380 w425399) (w365380 w332852) t' (G := G.map (mapRingHom (residue W))) ?_ ?_ ?_ (w365380 hsy) (w365380 hs) ?_
    · rw [← w830936, hG]; exact (congrArg V.v040221 g.root).trans V.w156057
    · rw [w846154, w716216, derivative_map, ← w830936, ← w830936]
      rw [← hG, w846154, w716216, derivative_map] at w942729
      by_contra! e
      have := U.valuation.map_add_lt (lt a (w441057 ha) _ (not_not.1 (mt (one _ (w617146 _)) e.1)))
        (lt b (w441057 hb) _ (not_not.1 (mt (one _ (w617146 _)) e.2)))
      simp [w942729] at this
    · intro a₀ m₀
      obtain ⟨a, m, rfl⟩ := (w636913 a₀).1 m₀
      obtain ⟨n, p, hp, e⟩ := w791210 h.w005433 g (lc m)
      obtain ⟨p, rfl⟩ := w811162 p hp
      refine ⟨_, pow_mem (w365380 hB) n, by rw [map_pow, one _ hB hh, one_pow], _, Eq.trans ?_ (w830936 p)⟩
      rw [← V.w297342 (le hB), ← V.w574632 (pow_mem (le hB) n) (le m), ← e]; rfl
    · rw [V.w574632 (le hs) hyV, mul_div_cancel_left₀ _ s0]
      exact ((h.closure _ _ ⊤ (fun _ => trivial) _ t').2.2.2.1 _).1 hy P (hP _ (w365380 w425399))
  rw [V.w574632 (le hs) hyV, mul_div_cancel_left₀ _ s0] at this
  obtain ⟨t, ht, e, m⟩ := this
  exact (hI ⟨t, ht⟩ m).ne e

end w439130.v240138.w391727
