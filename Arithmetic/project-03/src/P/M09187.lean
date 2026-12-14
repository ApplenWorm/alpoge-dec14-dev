module
public import P.M99216
public import P.M44973

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

namespace w881286

section Ring
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)

private def w798461 : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    rw [map_mul]
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [AbsoluteValue.map_neg] using ha

private def w496900 : Subring F[X] := (mapRingHom (w798461 w hw).subtype).range

private lemma w605083 {p : F[X]} : p ∈ w496900 w hw ↔ ∀ n, w (p.coeff n) ≤ 1 := by
  rw [w496900, mem_map_range, Subring.range_subtype]
  rfl

private lemma w412331 {p : F[X]} (hp : p ∈ w496900 w hw) : derivative p ∈ w496900 w hw := by
  rw [w605083] at *
  intro n
  rw [coeff_derivative]
  exact (w798461 w hw).mul_mem (hp _)
    ((w798461 w hw).add_mem (natCast_mem (w798461 w hw) n) (w798461 w hw).one_mem)

private lemma w290570 {a : F} (ha : w a ≤ 1) : C a ∈ w496900 w hw := by
  rw [w605083]
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

private lemma v132512 {p : F[X]} (hp : p ∈ w496900 w hw) {c : F} (hc : w c ≤ 1) :
    w (p.eval c) ≤ 1 := by
  obtain ⟨p', rfl⟩ := hp
  have e : (mapRingHom (w798461 w hw).subtype p').eval c =
      (w798461 w hw).subtype (p'.eval ⟨c, hc⟩) := by
    rw [coe_mapRingHom, eval_map, ← eval₂_hom]
    rfl
  rw [e]
  exact (p'.eval ⟨c, hc⟩).2

private lemma w129059 {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    (hM : ∀ i j, M i j ∈ w496900 w hw) :
    M.det ∈ w496900 w hw ∧ ∀ i j, M.adjugate i j ∈ w496900 w hw := by
  choose M' hM' using hM
  have e : M = (mapRingHom (w798461 w hw).subtype).mapMatrix (Matrix.of M') := by
    ext i j : 1
    exact (hM' i j).symm
  refine ⟨⟨(Matrix.of M').det, ?_⟩, fun i j => ⟨(Matrix.of M').adjugate i j, ?_⟩⟩
  · rw [RingHom.map_det, ← e]
  · rw [e, ← RingHom.map_adjugate]
    rfl

variable (m : ℕ) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X])

private lemma w650668 (hT : ∀ l l' a, T l l' a ∈ w496900 w hw)
    (hm : w ((m + 1 : F))⁻¹ ≤ 1) (l : Fin (m + 1)) (k : ℕ) (a : Fin (m + 1)) :
    w758558 m T l k a ∈ w496900 w hw := by
  have hC := w290570 w hw hm
  obtain ⟨w557112, hadj⟩ := w129059 w hw (w824580 m T) fun i j => hT i j 0
  have w637352 : ∀ l a, w208036 m T l a ∈ w496900 w hw := fun l a => by
    simp only [w208036, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact (w496900 w hw).mul_mem hC (hadj _ _)
  have hderiv : ∀ l a, w175068 m T l a ∈ w496900 w hw := fun l a => by
    simp only [w175068, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
    refine (w496900 w hw).mul_mem hC (Subring.sum_mem _ fun j _ => (w496900 w hw).mul_mem
      (Subring.sum_mem _ fun b _ => Subring.sum_mem _ fun c _ =>
        (w496900 w hw).mul_mem (w412331 w hw (hT _ _ _)) (hT _ _ _)) (hadj _ _))
  induction k generalizing a with
  | zero => exact w637352 l a
  | succ k ih =>
    simp only [w758558]
    refine (w496900 w hw).add_mem ((w496900 w hw).sub_mem
      ((w496900 w hw).mul_mem (w412331 w hw (ih a)) w557112)
      ((w496900 w hw).mul_mem ((w496900 w hw).mul_mem (natCast_mem (w496900 w hw) _) (ih a))
        (w412331 w hw w557112)))
      (Subring.sum_mem _ fun b _ => (w496900 w hw).mul_mem (ih b) (hderiv b a))

end Ring


section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w667620 (hV : w189488) (O : v566686 F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, v080867 O (x + y) = v080867 O x + v080867 O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, v080867 O (x * y) = v080867 O x * v080867 O y) ∧
    ∀ c : F, v080867 O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

variable (w : AbsoluteValue F ℝ) (𝓑 : v354052 F K) (O : v566686 F K)

private def w680116 (f : K) : Prop := ∀ n : ℕ, 𝓑.D^[n] f ∈ O.1 ∧ w (v080867 O (𝓑.D^[n] f)) ≤ 1

variable {w 𝓑 O}

omit [NumberField F] in
private lemma w680116.v187407 {f : K} (hf : w680116 w 𝓑 O f) : w680116 w 𝓑 O (𝓑.D f) := fun n => by
  rw [← Function.iterate_succ_apply]
  exact hf (n + 1)

omit [NumberField F] in
private lemma w680116.w620175 {f : K} (hf : f ∈ O.1) (w573381 : w (v080867 O f) ≤ 1)
    (hd : w680116 w 𝓑 O (𝓑.D f)) : w680116 w 𝓑 O f
  | 0 => ⟨hf, w573381⟩
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact hd n

private lemma w680116.const (hV : w189488) {c : F} (hc : w c ≤ 1) :
    w680116 w 𝓑 O (algebraMap F K c) := by
  refine w680116.w620175 (O.2.1 c) (by rwa [(w667620 hV O).2.2]) fun n => ?_
  rw [Derivation.map_algebraMap, iterate_map_zero]
  refine ⟨O.1.zero_mem, ?_⟩
  rw [← (algebraMap F K).map_zero, (w667620 hV O).2.2, map_zero]
  exact zero_le_one

private lemma w680116.add (hV : w189488) (hw : IsNonarchimedean w) {f g : K}
    (hf : w680116 w 𝓑 O f) (hg : w680116 w 𝓑 O g) : w680116 w 𝓑 O (f + g) := fun n => by
  rw [iterate_map_add]
  refine ⟨add_mem (hf n).1 (hg n).1, ?_⟩
  rw [(w667620 hV O).1 _ (hf n).1 _ (hg n).1]
  exact (hw _ _).trans (max_le (hf n).2 (hg n).2)

private lemma w680116.mul (hV : w189488) (hw : IsNonarchimedean w) {f g : K}
    (hf : w680116 w 𝓑 O f) (hg : w680116 w 𝓑 O g) : w680116 w 𝓑 O (f * g) := by
  intro n
  induction n generalizing f g with
  | zero =>
    have w029106 : f ∈ O.1 ∧ w (v080867 O f) ≤ 1 := hf 0
    have hg0 : g ∈ O.1 ∧ w (v080867 O g) ≤ 1 := hg 0
    refine ⟨mul_mem w029106.1 hg0.1, ?_⟩
    change w (v080867 O (f * g)) ≤ 1
    rw [(w667620 hV O).2.1 _ w029106.1 _ hg0.1, map_mul]
    nlinarith [w029106.2, hg0.2, w.nonneg (v080867 O f), w.nonneg (v080867 O g)]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := ih hf hg.v187407
    have h2 := ih hg hf.v187407
    rw [iterate_map_add]
    refine ⟨add_mem h1.1 h2.1, ?_⟩
    rw [(w667620 hV O).1 _ h1.1 _ h2.1]
    exact (hw _ _).trans (max_le h1.2 h2.2)

private lemma w680116.pow (hV : w189488) (hw : IsNonarchimedean w) {f : K}
    (hf : w680116 w 𝓑 O f) (k : ℕ) : w680116 w 𝓑 O (f ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, ← (algebraMap F K).map_one]
    exact w680116.const hV (by simp)
  | succ k ih => rw [pow_succ]; exact ih.mul hV hw hf

end Values

section Dual
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w331018 (hV : w189488) (O : v566686 F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ v080867 O (aeval t p) = p.eval (v080867 O t) := by
  obtain ⟨w081924, hmul, hc⟩ := w667620 hV O
  have w462571 : ∀ n : ℕ, t ^ n ∈ O.1 ∧ v080867 O (t ^ n) = v080867 O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, w081924 _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (w462571 n).1, by rw [hmul _ ha _ (w462571 n).1, hc, (w462571 n).2]⟩

private theorem w963184 (hV : w189488) (O : v566686 F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ v080867 O (∑ i ∈ s, f i) = ∑ i ∈ s, v080867 O (f i) := by
  classical
  obtain ⟨w081924, -, hc⟩ := w667620 hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [w081924 _ (hf a) _ ih.1, ih.2]⟩

private theorem w996269 (hV : w189488) (𝓑 : v354052 F K) (O : v566686 F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (w637352 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (w887323 𝓑.m 𝓑.table).eval (v080867 O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    v080867 O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (w758558 𝓑.m 𝓑.table l k a).eval (v080867 O 𝓑.t) * v080867 O (𝓑.ω a)) /
        (w887323 𝓑.m 𝓑.table).eval (v080867 O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := w667620 hV O
  have w453135 : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact w637352 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  have w697374 : ∀ n : ℕ, aeval 𝓑.t (w887323 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      v080867 O (aeval 𝓑.t (w887323 𝓑.m 𝓑.table) ^ n) =
        (w887323 𝓑.m 𝓑.table).eval (v080867 O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := w331018 hV O ht (w887323 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have w220495 : ∀ a, aeval 𝓑.t (w758558 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (w331018 hV O ht _).1 (hω a)
  have h := congrArg (v080867 O) (w345905 𝓑 l k)
  rw [hmul _ (w697374 (k + 1)).1 _ (w453135 k), (w697374 (k + 1)).2,
    (w963184 hV O Finset.univ _ w220495).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (w331018 hV O ht _).1 _ (hω a), (w331018 hV O ht _).2]

theorem w139195 (hV : w189488) (𝓑 : v354052 F K) (y : K) (H : ℝ) (O : v566686 F K)
    (hP : w712604 𝓑 y H O) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1) (hm : w ((𝓑.m + 1 : F))⁻¹ ≤ 1)
    (w895881 : w (v080867 O 𝓑.t) ≤ 1) (w611701 : ∀ a, w (v080867 O (𝓑.ω a)) ≤ 1)
    (w085651 : w ((w887323 𝓑.m 𝓑.table).eval (v080867 O 𝓑.t))⁻¹ ≤ 1) (b : 𝓑.v185394) (n : ℕ) :
    𝓑.D^[n] (𝓑.s b) ∈ O.1 ∧ w (v080867 O (𝓑.D^[n] (𝓑.s b))) ≤ 1 := by
  obtain ⟨w886360, hdisc, w483853⟩ := hP
  have w686547 : 𝓑.t ∈ O.1 := (w483853 𝓑.t (Or.inl rfl)).1
  have hω : ∀ a, 𝓑.ω a ∈ O.1 := fun a => (w483853 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))).1
  have w637352 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (w483853 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hΔ : (w887323 𝓑.m 𝓑.table).eval (v080867 O 𝓑.t) ≠ 0 := hdisc
  have w724196 : ∀ l k a, w758558 𝓑.m 𝓑.table l k a ∈ w496900 w hw := fun l k a =>
    w650668 w hw 𝓑.m 𝓑.table (fun l l' a => (w605083 w hw).2 (hT l l' a)) hm l k a
  have w360448 : ∀ l, w680116 w 𝓑 O (𝓑.dual l) := by
    intro l k
    have hk : 𝓑.D^[k] (𝓑.dual l) ∈ O.1 := by
      induction k with
      | zero => exact w637352 l
      | succ j ih => rw [Function.iterate_succ_apply']; exact w886360 _ ih
    refine ⟨hk, ?_⟩
    rw [w996269 hV 𝓑 O w886360 w686547 hω w637352 hΔ l k, div_eq_mul_inv, map_mul, ← inv_pow,
      map_pow]
    have hnum : w (∑ a, (w758558 𝓑.m 𝓑.table l k a).eval (v080867 O 𝓑.t) *
        v080867 O (𝓑.ω a)) ≤ 1 :=
      (w798461 w hw).sum_mem fun a _ => (w798461 w hw).mul_mem (v132512 w hw (w724196 l k a) w895881)
        (w611701 a)
    have w462571 : w ((w887323 𝓑.m 𝓑.table).eval (v080867 O 𝓑.t))⁻¹ ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (w.nonneg _) w085651
    have h0 := pow_nonneg (w.nonneg ((w887323 𝓑.m 𝓑.table).eval (v080867 O 𝓑.t))⁻¹) (k + 1)
    nlinarith [w.nonneg (∑ a, (w758558 𝓑.m 𝓑.table l k a).eval (v080867 O 𝓑.t) *
        v080867 O (𝓑.ω a))]
  have w564285 : w680116 w 𝓑 O 𝓑.t := by
    refine w680116.w620175 w686547 w895881 ?_
    rw [𝓑.w308399, ← (algebraMap F K).map_one]
    exact w680116.const hV (by simp)
  exact ((w564285.pow hV hw _).mul hV hw (w360448 b.1)) n

end Dual

end w881286

end w387988.w897473
