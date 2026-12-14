module
public import P.M53106

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField Module
open w387988.w897473 (v354052 v024771)

namespace w531718

def w291275 {R : Type*} [CommRing R] (p : R[X][X]) (b : ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ b

variable {R : Type*} [CommRing R]

theorem w291275.mono {p : R[X][X]} {a b : ℕ} (h : w291275 p a) (hab : a ≤ b) : w291275 p b :=
  fun i => (h i).trans hab

theorem w774642 (c : R[X]) : w291275 (C c) c.natDegree := by
  intro i
  rw [coeff_C]
  split_ifs <;> simp

theorem w456748 : w291275 (X : R[X][X]) 0 := by
  intro i
  rw [coeff_X]
  split_ifs <;> simp

theorem w944149 (b : ℕ) : w291275 (0 : R[X][X]) b := fun i => by simp

theorem w858266 (z : ℤ) : w291275 (z : R[X][X]) 0 := by
  intro i
  rw [← C_eq_intCast, coeff_C]
  split_ifs <;> simp

theorem w291275.add {p q : R[X][X]} {b : ℕ} (hp : w291275 p b) (hq : w291275 q b) :
    w291275 (p + q) b := fun i => by
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp i) (hq i)

theorem w291275.v121055 {p q : R[X][X]} {b : ℕ} (hp : w291275 p b) (hq : w291275 q b) :
    w291275 (p - q) b := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp i) (hq i))

theorem w087214 {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) {b : ℕ} (h : ∀ i ∈ s, w291275 (f i) b) :
    w291275 (∑ i ∈ s, f i) b := fun e => by
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi e

theorem w291275.mul {p q : R[X][X]} {a b : ℕ} (hp : w291275 p a) (hq : w291275 q b) :
    w291275 (p * q) (a + b) := fun e => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem w075848 {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, w291275 (f i) (b i)) : w291275 (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (w774642 (1 : R[X])).mono (by simp)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w291275.pow {p : R[X][X]} {a : ℕ} (hp : w291275 p a) (e : ℕ) : w291275 (p ^ e) (e * a) := by
  simpa using w075848 (Finset.range e) (fun _ => p) (fun _ => a) fun _ _ => hp

theorem w916354 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X][X]) {b : ℕ}
    (h : ∀ i j, w291275 (A i j) b) : w291275 A.det (Fintype.card n * b) := by
  rw [Matrix.det_apply']
  refine w087214 _ _ fun σ _ => ?_
  have w728137 := w075848 Finset.univ (fun i => A (σ i) i) (fun _ => b) fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at w728137
  simpa using (w858266 _).mul w728137

theorem w250281 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  have hd := w916354 (A.map C) fun i j => (w774642 (A i j)).mono (h i j)
  have he : (A.map C).det = C A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  simpa [he] using hd 0

theorem w026747 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (M i j).natDegree ≤ b) : w291275 M.charpoly (Fintype.card n * b) := by
  refine w916354 _ fun i j => ?_
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  refine w291275.v121055 ?_ ((w774642 _).mono (h i j))
  split_ifs
  · exact w456748.mono (Nat.zero_le _)
  · exact w944149 _

theorem w717583 (p : R[X][X]) (c : R[X]) {b m : ℕ} (hp : w291275 p b) (hm : p.natDegree ≤ m) :
    w291275 (p.comp (C c * X)) (b + m * c.natDegree) := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine w087214 _ _ fun e he => ?_
  have hq : w291275 (C c * X) c.natDegree := by simpa using (w774642 c).mul w456748
  refine ((w774642 (p.coeff e)).mul (hq.pow e)).mono (add_le_add ?_ ?_)
  · exact (hp e)
  · exact Nat.mul_le_mul_right _ ((le_natDegree_of_mem_supp e he).trans hm)


section Reduced

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : v354052 k K)

theorem w227307 (p : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) = aeval 𝓑.t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

def w918797 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun l l' => ((𝓑.m + 1 : ℕ) : k[X]) * 𝓑.table l l' 0

theorem w488983 (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') = aeval (AdjoinSimple.gen k 𝓑.t) (w918797 𝓑 l l') := by
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.w692732, mul_one, ← w227307, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin, w918797, map_mul, map_natCast, nsmul_eq_mul, mul_comm]
  · intro a _ ha
    rw [← w227307, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.w412264 a ha, smul_zero]
  · simp

def w144814 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ := fun l l' => 𝓑.ω.repr (𝓑.dual l') l

theorem w952607 : (w918797 𝓑).map (aeval (AdjoinSimple.gen k 𝓑.t)) * w144814 𝓑 = 1 := by
  refine Matrix.ext fun a l' => ?_
  have hsum : 𝓑.ω a * 𝓑.dual l' = ∑ l, w144814 𝓑 l l' • (𝓑.ω a * 𝓑.ω l) := by
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_smul_comm _ _ _
  rw [Matrix.mul_apply, Matrix.one_apply, ← 𝓑.w075722 a l', hsum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, w488983, Matrix.map_apply, mul_comm]

def w503575 : k[X] := (w918797 𝓑).det

theorem w499365 :
    (w918797 𝓑).adjugate.map (aeval (AdjoinSimple.gen k 𝓑.t)) =
      aeval (AdjoinSimple.gen k 𝓑.t) (w503575 𝓑) • w144814 𝓑 := by
  set ψ := (aeval (AdjoinSimple.gen k 𝓑.t) : k[X] →ₐ[k] k⟮𝓑.t⟯).toRingHom
  have hadj : (w918797 𝓑).adjugate.map ψ = ((w918797 𝓑).map ψ).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have w557112 : ψ (w503575 𝓑) = ((w918797 𝓑).map ψ).det := by
    rw [w503575, RingHom.map_det, RingHom.mapMatrix_apply]
  change (w918797 𝓑).adjugate.map ψ = ψ (w503575 𝓑) • w144814 𝓑
  rw [hadj, w557112]
  calc ((w918797 𝓑).map ψ).adjugate = ((w918797 𝓑).map ψ).adjugate * ((w918797 𝓑).map ψ * w144814 𝓑) := by
        rw [show (w918797 𝓑).map ψ * w144814 𝓑 = 1 from w952607 𝓑, Matrix.mul_one]
    _ = ((w918797 𝓑).map ψ).det • w144814 𝓑 := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem w682225 : w503575 𝓑 ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (w952607 𝓑)
  rw [Matrix.det_mul, Matrix.det_one, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    show (w918797 𝓑).det = w503575 𝓑 from rfl, h, map_zero, zero_mul] at h1
  exact zero_ne_one h1

theorem w784119 (l' : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (w503575 𝓑) * 𝓑.dual l' = ∑ l, aeval 𝓑.t ((w918797 𝓑).adjugate l l') * 𝓑.ω l := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrFun (congrFun (w499365 𝓑) l) l'
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← w227307, ← w227307, h, Algebra.smul_def, ← mul_assoc, ← map_mul]
  rfl

end Reduced

section Element

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : v354052 k K)

def w171812 (c : 𝓑.v185394 → k) (l : Fin (𝓑.m + 1)) : k[X] :=
  ∑ a : 𝓑.v185394, C (c a) * X ^ (a.2 : ℕ) * (w918797 𝓑).adjugate l a.1

theorem w903337 (c : 𝓑.v185394 → k) :
    aeval 𝓑.t (w503575 𝓑) * ∑ a, c a • 𝓑.s a = ∑ l, aeval 𝓑.t (w171812 𝓑 c l) * 𝓑.ω l := by
  simp only [w171812, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := w784119 𝓑 a.1
  calc aeval 𝓑.t (w503575 𝓑) * (c a • 𝓑.s a)
      = (algebraMap k K (c a) * 𝓑.t ^ (a.2 : ℕ)) * (aeval 𝓑.t (w503575 𝓑) * 𝓑.dual a.1) := by
        rw [w387988.w897473.v354052.s, Algebra.smul_def]; ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, aeval_C, map_pow, aeval_X]
        ring

def w040556 (q : Fin (𝓑.m + 1) → k[X]) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun a b => ∑ l, q l * 𝓑.table l a b

theorem w882817 (q : Fin (𝓑.m + 1) → k[X]) (a : Fin (𝓑.m + 1)) :
    (∑ l, aeval 𝓑.t (q l) * 𝓑.ω l) * 𝓑.ω a = ∑ b, aeval 𝓑.t (w040556 𝓑 q a b) * 𝓑.ω b := by
  simp only [w040556, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, 𝓑.mul_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end Element

theorem w739136 {A F : Type*} [CommRing A] [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (f : A →+* F) (M : Matrix n n A) (z : F) (w : n → F) (hw : w ≠ 0)
    (h : ∀ a, z * w a = ∑ b, f (M a b) * w b) : M.charpoly.eval₂ f z = 0 := by
  rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, funext fun a => ?_⟩
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply, sub_eq_zero, h a]
  simp [Matrix.mulVec, dotProduct]

section Degrees

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : v354052 k K) {D : ℕ}

theorem w388843 (hd : ∀ l, 𝓑.d l ≤ D) (l a b : Fin (𝓑.m + 1)) :
    (𝓑.table l a b).natDegree ≤ 2 * D := by
  by_cases h : 𝓑.table l a b = 0
  · simp [h]
  · have := 𝓑.w495396 l a b h
    have := hd l
    have := hd a
    omega

theorem w117668 (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    (w918797 𝓑 l l').natDegree ≤ 2 * D := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact w388843 𝓑 hd l l' 0

theorem w959190 (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    ((w918797 𝓑).adjugate l l').natDegree ≤ (𝓑.m + 1) * (2 * D) := by
  rw [Matrix.adjugate_apply]
  refine (w250281 _ fun i j => ?_).trans (by rw [Fintype.card_fin])
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact w117668 𝓑 hd i j

theorem w870818 (hd : ∀ l, 𝓑.d l ≤ D) : (w503575 𝓑).natDegree ≤ (𝓑.m + 1) * (2 * D) :=
  (w250281 _ fun i j => w117668 𝓑 hd i j).trans (by rw [Fintype.card_fin])

theorem w764444 (hd : ∀ l, 𝓑.d l ≤ D) {J : ℕ} (hj : ∀ a : 𝓑.v185394, (a.2 : ℕ) ≤ J)
    (c : 𝓑.v185394 → k) (l : Fin (𝓑.m + 1)) : (w171812 𝓑 c l).natDegree ≤ J + (𝓑.m + 1) * (2 * D) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (hj a)
  · exact w959190 𝓑 hd l a.1

theorem w191382 (hd : ∀ l, 𝓑.d l ≤ D) {Q : ℕ} (q : Fin (𝓑.m + 1) → k[X])
    (hq : ∀ l, (q l).natDegree ≤ Q) (a b : Fin (𝓑.m + 1)) : (w040556 𝓑 q a b).natDegree ≤ Q + 2 * D :=
  natDegree_sum_le_of_forall_le _ _ fun l _ =>
    natDegree_mul_le.trans (add_le_add (hq l) (w388843 𝓑 hd l a b))

theorem w119525 (l : Fin (𝓑.m + 1)) : 𝓑.d l ≤ Fintype.card 𝓑.v185394 + 1 := by
  have h : 𝓑.d l - 1 ≤ Fintype.card 𝓑.v185394 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.single_le_sum (f := fun l => 𝓑.d l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  omega

end Degrees

end w531718

theorem w043455 : w531718 := by
  intro hS hF g m
  refine ⟨m + m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) + m * (m * (2 * (g + 1))), ?_⟩
  intro k K _ _ _ _ hK hg t y ht hm hy hadj
  classical
  obtain ⟨𝓑, rfl, w387345⟩ := hS k K hK t ht
  obtain ⟨-, w477261, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.v185394 = g := by rw [← hg, hgen w387345]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ w531718.w119525 𝓑 l
  have hj : ∀ a : 𝓑.v185394, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (w477261 y hy)
  set Δ := w531718.w503575 𝓑 with w963605
  set M := w531718.w040556 𝓑 (w531718.w171812 𝓑 c) with w357003
  set G₀ := M.charpoly.comp (C Δ * X) with w149303
  have hΔ : Δ ≠ 0 := w531718.w682225 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, w531718.w903337, w531718.w882817]
  have hχ := w531718.w739136 (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _ (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.w692732] using congrFun h 0) hz
  have w432456 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [w149303, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have w627902 : G₀.natDegree = 𝓑.m + 1 := by
    rw [w149303, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_C_mul_X Δ hΔ,
      mul_one]
  have w026803 : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at w627902
    omega
  have hcont : G₀.content ≠ 0 := fun h => w026803 (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [w432456] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, w627902]
    omega
  · rw [natDegree_primPart, w627902, hm]
  · rw [natDegree_primPart, w627902]
    omega
  · have w734129 : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at w734129
        exact (mul_eq_zero.1 w734129.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [w734129, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      w531718.w191382 𝓑 hd _
        (w531718.w764444 𝓑 hd hj c) a b
    have w298630 := w531718.w026747 M hM
    rw [Fintype.card_fin] at w298630
    have hG := w531718.w717583 M.charpoly Δ w298630
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) i
    have w760243 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * (g + 1)) := w531718.w870818 𝓑 hd
    calc (G₀.coeff i).natDegree
        ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) + (𝓑.m + 1) * Δ.natDegree := hG
      _ ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) +
            (𝓑.m + 1) * ((𝓑.m + 1) * (2 * (g + 1))) := by gcongr
      _ ≤ _ := by
        rw [add_assoc (𝓑.m + 1)]
        exact Nat.le_add_left _ _

end w439130.w843312
