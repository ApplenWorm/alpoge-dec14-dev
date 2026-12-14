import P.M05561
import P.M38803
import P.M10589
import P.M44329
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {Λ Λ' : v574918 l} {i j : Fin n} {m ε : ℤ} {β β' ν μ q : Fin l → ℤ}
variable (H Λ) in
def v405338 (β : Fin l → ℤ) : Prop := ∃ i j m, w129986 H i j m β ∧ H.wt i ∈ Λ
theorem v405338.v480196 (h : v405338 H Λ β) : v405338 H Λ (-β) := let ⟨i, j, m, c, k⟩ := h; ⟨j, i, m, c.symm, w532924 c.w224517 k⟩
variable (H Λ) in
def w230289 : AddSubgroup (Fin l → ℤ) where
  carrier := {q | ∃ s : Multiset (Fin l → ℤ), (∀ β ∈ s, v405338 H Λ β) ∧ s.sum = q}
  zero_mem' := ⟨0, by simp, rfl⟩
  add_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s + t, fun β h => (Multiset.mem_add.1 h).elim (a β) (c β), by rw [Multiset.sum_add, b, d]⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s.map Neg.neg, Multiset.forall_mem_map_iff.2 fun β h => (a β h).v480196, by
    rw [Multiset.sum_map_neg', b]⟩
theorem v405338.v054026 (h : v405338 H Λ β) : β ∈ w230289 H Λ := ⟨{β}, fun _ k => Multiset.mem_singleton.1 k ▸ h, Multiset.sum_singleton β⟩
variable (σ : Std H)
include σ
theorem w661674 (h : ∑ a, (H.wt a ⬝ᵥ q) ^ 2 = 0) : q = 0 := funext fun k => by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h a (Finset.mem_univ a))
  rwa [e, single_one_dotProduct] at this
theorem w048398 (h : q ∈ w230289 H Λ) (k : ∀ i, H.wt i ∈ Λ → H.wt i ⬝ᵥ q = 0) : q = 0 := by
  obtain ⟨s, a, e⟩ := h
  suffices ∑ a, H.wt a ⬝ᵥ s.sum * H.wt a ⬝ᵥ q = 0 from w661674 σ (by simpa only [e, sq] using this)
  refine Multiset.sum_induction (fun y => ∑ a, H.wt a ⬝ᵥ y * H.wt a ⬝ᵥ q = 0) s (fun x y b c => by
    simp only [dotProduct_add, add_mul, Finset.sum_add_distrib, b, c, add_zero]) (by simp) fun β h => ?_
  obtain ⟨i, j, m, c, f⟩ := a β h
  have := c.w628307 q
  rw [k i f, mul_zero] at this
  omega
theorem v405338.w785338 (c : w129986 H i j m β) (k : H.wt i ∈ Λ) (h : v405338 H Λ β') : v405338 H Λ (β' - (H.wt i ⬝ᵥ β') • β) := by
  obtain ⟨i', j', m', c', k'⟩ := h
  obtain ⟨a, e⟩ := σ.w848984 c ⟨i', rfl⟩
  have a0 : H.wt a ≠ 0 := fun z => c'.v579514 (by rw [← c.v153280 (H.wt i'), ← e, z, map_zero])
  obtain ⟨b, r, ν, d⟩ := σ.w672810 a0
  refine ⟨a, b, r, ?_, e ▸ σ.w767972 (w452039 c k) k'⟩
  convert d using 1
  refine dotProduct_eq _ _ fun v => ?_
  have := LinearMap.congr_fun (σ.conj (w452039 c k) c' d e) (w476069.w785338 (H.wt i) β v)
  rw [Module.End.mul_apply, Module.End.mul_apply, c.v153280, w224420 (H.wt i'), map_sub, map_smul, c.v153280, ← e, w224420 (H.wt a),
    sub_right_inj] at this
  rw [dotProduct_comm ν, ← smul_left_injective ℤ a0 this, w851902, dotProduct_comm _ v, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, mul_comm]
theorem v092244 (c : w129986 H i j m β) (k : H.wt i ∈ Λ) (h : v405338 H Λ β') (f : H.wt i ⬝ᵥ β' < 0) : β + β' = 0 ∨ v405338 H Λ (β + β') := by
  have a := v405338.w785338 σ c k h
  obtain ⟨i', j', m', c', k'⟩ := h
  have a' := v405338.w785338 σ c' k' ⟨i, j, m, c, k⟩
  have e := c.w628307 β'
  have e' := c'.w628307 β
  have p := c.v585129
  have p' := c'.v585129
  simp only [mul_comm (H.wt _ ⬝ᵥ β')] at e'
  obtain f1 | f1 : H.wt i ⬝ᵥ β' = -1 ∨ H.wt i ⬝ᵥ β' = -2 := by have := c'.w236842 i; omega
  · exact Or.inr (by simpa only [f1, neg_smul, one_smul, sub_neg_eq_add, add_comm] using a)
  obtain f2 | f2 : H.wt i' ⬝ᵥ β = -1 ∨ H.wt i' ⬝ᵥ β = -2 := by
    have := c.w236842 i'
    have : H.wt i' ⬝ᵥ β < 0 := by_contra fun z => by nlinarith [mul_nonneg p'.le (not_lt.1 z)]
    omega
  · exact Or.inr (by simpa only [f2, neg_smul, one_smul, sub_neg_eq_add] using a')
  refine Or.inl (w661674 σ ?_)
  simp only [dotProduct_add, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [f1] at e
  rw [f2] at e'
  linarith
theorem w794718 (e0 : 0 < ε) (hq : q ∈ w230289 H Λ) (a : ∀ i, H.wt i ∈ Λ → |H.wt i ⬝ᵥ ν| ≤ ε ∧ (ε ∣ H.wt i ⬝ᵥ ν → H.wt i ∈ Λ'))
    (b : ∀ i, H.wt i ∈ Λ → |H.wt i ⬝ᵥ μ| ≤ ε) (e : ν = μ + ε • q) : ∃ ω ∈ w104045 H Λ', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ μ := by
  obtain ⟨s, h, rfl⟩ := hq
  induction hN : s.card using Nat.strong_induction_on generalizing s ν with
  | _ N ih =>
  subst hN
  rcases s.empty_or_exists_mem with rfl | ⟨β, z⟩
  · exact ⟨1, one_mem _, fun v => by simp [e]⟩
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem z
  obtain ⟨⟨i, j, m, c, k⟩, h⟩ := Multiset.forall_mem_cons.1 h
  by_cases f : ∃ β' ∈ s, H.wt i ⬝ᵥ β' < 0
  · obtain ⟨β', z', f⟩ := f
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem z'
    obtain ⟨h', h⟩ := Multiset.forall_mem_cons.1 h
    rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc β] at e
    rcases v092244 σ c k h' f with g | g
    · exact ih _ (by simp only [Multiset.card_cons]; omega) a s h (by rwa [g, zero_add] at e) rfl
    · exact ih _ (by simp only [Multiset.card_cons]; omega) a _ (Multiset.forall_mem_cons.2 ⟨g, h⟩)
        (by rwa [Multiset.sum_cons]) rfl
  have f1 : H.wt i ⬝ᵥ ν = ε := by
    have p : 0 ≤ H.wt i ⬝ᵥ s.sum := Multiset.sum_induction (fun y => 0 ≤ H.wt i ⬝ᵥ y) s
      (fun x y b c => dotProduct_add _ x y ▸ add_nonneg b c) (dotProduct_zero _).ge fun β' h => not_lt.1 fun z => f ⟨_, h, z⟩
    have := congrArg (H.wt i ⬝ᵥ ·) e
    simp only [Multiset.sum_cons, dotProduct_add, dotProduct_smul, c.two, smul_eq_mul] at this
    nlinarith [abs_le.1 (a i k).1, abs_le.1 (b i k), mul_nonneg e0.le p]
  have f2 : ∀ v, w476069.w785338 (H.wt i) β v ⬝ᵥ ν = v ⬝ᵥ (ν - ε • β) := fun v => by
    rw [w851902, f1, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_comm]
  obtain ⟨ω, p, r⟩ := ih _ (by simp) (ν := ν - ε • β) (fun d g => by
    obtain ⟨d', g'⟩ := σ.w848984 c ⟨d, rfl⟩
    refine ⟨by rw [← f2, ← g']; exact (a d' (g' ▸ σ.w767972 (w452039 c k) g)).1, fun z => (a d g).2 ?_⟩
    rw [dotProduct_sub, dotProduct_smul] at z
    exact (dvd_sub_left (dvd_mul_right _ _)).1 z) s h (by rw [e, Multiset.sum_cons]; module) rfl
  exact ⟨_, mul_mem (w452039 c ((a i k).2 (f1 ▸ dvd_rfl))) p, fun v => (f2 _).trans (r v)⟩
theorem w271716 (e0 : 0 < ε) (ν) : ∃ η, ∀ i, |H.wt i ⬝ᵥ (ν - ε • η)| ≤ ε := by
  let f := fun η : Fin l → ℤ => (∑ a, (H.wt a ⬝ᵥ (ν - ε • η)) ^ 2).toNat
  have k : ∀ i, H.wt i ⬝ᵥ (ν - ε • Function.argmin f) ≤ ε := fun i => not_lt.1 fun z => by
    obtain ⟨j, m, β, c⟩ := σ.w672810 (w261365 (e0.trans z).ne')
    have a := Function.argmin_le f (Function.argmin f + β)
    have b := c.w628307 (ν - ε • Function.argmin f)
    rw [Int.toNat_le, Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), smul_add, ← sub_sub] at a
    generalize ν - ε • Function.argmin f = y at *
    have : ∑ a, (H.wt a ⬝ᵥ (y - ε • β)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ y) ^ 2 - ε * (2 * ∑ a, H.wt a ⬝ᵥ β * H.wt a ⬝ᵥ y) +
        ε ^ 2 * ∑ a, (H.wt a ⬝ᵥ β) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    nlinarith [mul_pos (mul_pos e0 c.v585129) (sub_pos.2 z)]
  refine ⟨_, fun i => abs_le.2 ⟨?_, k i⟩⟩
  obtain ⟨j, e⟩ := w224517 σ i
  have := k j
  rw [w964868 e] at this
  omega
omit σ

variable {R : Type} [CommRing R] {A : Subring R} {g g' : w427199 n R}
theorem w762491 (γ : w753623 H A) {ω} (h : ω ∈ w104045 H Λ) : ∃ s ∈ G H Λ A, ∃ w, v174850 H w s ∧ ∀ v, w v = ω v := by
  obtain ⟨s, a, w, b, c⟩ := γ.w413819 h
  exact ⟨_, w498036 γ.two a, w, fun i j f => congrArg Subtype.val (b i j f), LinearMap.congr_fun c⟩
theorem w147120 {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A')
    (h : g ∈ G H Λ A) : g.map φ ∈ G H Λ A' :=
  (sup_le (w935568 fun ν u p q => show φ.mapMatrix _ ∈ G H Λ A' from w956639 φ ν u ▸ v011509.w202949 (w553200 ν (k _ p) (k _ q)))
    (w185369 fun i a b c d => show φ.mapMatrix _ ∈ G H Λ A' from w124579 φ h2 i c ▸ v011509.w808477 a b (k _ d)) :
      T H A ⊔ U H A Λ ≤ (G H Λ A').comap (φ.mapMatrix : w427199 n R →+* w427199 n R')) h
theorem w600969 {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H A Ψ) : g.map φ ∈ U H ⊤ Ψ :=
  w185369 (M := (U H ⊤ Ψ).comap φ.mapMatrix) (fun i a b c _ => show φ.mapMatrix _ ∈ U H ⊤ Ψ from
    w124579 φ h2 i c ▸ v011509.w676317 a b trivial) h
theorem w292380 [IsLocalRing A] (γ : w753623 H A) (δ : w112899 H A) (h : g ∈ G H Λ A) (k : ∀ a b, H.wt a ⬝ᵥ ν ≠ H.wt b ⬝ᵥ ν → g a b = 0) :
    g ∈ G H (w095070 Λ ν) A := by
  have γ' := (δ.map A.subtype).tow161820
  have : Nontrivial R := A.subtype_injective.nontrivial
  obtain ⟨u, a, m, b, u', c, e⟩ := δ.v477196 (fun _ _ => γ.w497964 δ) (ν := ν) h fun a b f r _ => by
    rw [k a b (by rw [sub_dotProduct] at f; omega), zero_mul]
    exact zero_ne_one
  obtain ⟨w, d, e'⟩ := w340419 γ' a
  have s : ∀ {M : w427199 n R}, M ∈ w681938 H R (w095070 Λ ν) → ∀ {y ρ}, y ∈ w938593 H Λ A ρ → ρ = ν ∨ ρ = -ν →
      (y - 1) * M ∈ w681938 H R {v | v ⬝ᵥ ν ≠ 0} ∧ M * (y - 1) ∈ w681938 H R {v | v ⬝ᵥ ν ≠ 0} := fun p y ρ r t => by
    have := ((w340474 γ').1 (w087733 r)).2
    have z : ∀ v ∈ v836415 Λ ρ 0, v ⬝ᵥ ν ≠ 0 := fun v f z => by
      rcases t with rfl | rfl <;> simpa [z] using f.2
    exact ⟨w680974 this p fun v f w f' => by simpa [add_dotProduct, (w844146.1 f').2] using z v f,
      w680974 p this fun w f' v f => by simpa [add_dotProduct, (w844146.1 f').2] using z v f⟩
  have w586492 : g ∈ w681938 H R (w095070 Λ ν) := fun i j f => by_contra fun z => f (w844146.2 ⟨by_contra fun y => z (w433694 h i j y), by
    rw [sub_dotProduct, sub_eq_zero]; exact by_contra fun y => z (k i j y)⟩)
  have := w842307 (sub_mem w586492 (w433694 b)) (show g - m ∈ w681938 H R {v | v ⬝ᵥ ν ≠ 0} from by
    convert sub_mem (s (w433694 b) c (.inl rfl)).2 (s w586492 d (.inr rfl)).1 using 1
    rw [sub_mul, mul_sub, show w * g = m * u' by rw [e, mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e', one_mul]]
    noncomm_ring) fun v f z => z (w844146.1 f).2
  exact sub_eq_zero.1 this ▸ b
end w581521.w476069.w413174
