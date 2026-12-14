import P.M91947
import P.M93562

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : v827334 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

def w191499 (D : w001041 Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (i : Fin D.R) : w849910 k K :=
  (Y.x b ^ (D.e - 1))⁻¹ • D.ν i

def w657793 (D : w001041 Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (a : Fin D.P) :
    Module.Dual K (w849910 k K) :=
  (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a

variable (D : w001041 Y₀ Y g d b₀) (b : Fin (Y.M + 1))

theorem w499347 (i : Fin D.R) : w191499 D b i ∈ w553713 Y₀ Y g d b₀ b := by
  rw [D.w711280 b]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem w945735 (a : Fin D.P) : w657793 D b a ∈ w334086 Y₀ Y g d b₀ b := by
  rw [D.w513246 b]
  exact Submodule.subset_span ⟨a, rfl⟩

theorem w049790 (i : Fin D.R) : D.ν i = Y.x b ^ (D.e - 1) • w191499 D b i :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem w798059 (a : Fin D.P) : D.ω a = Y.x b ^ (D.kf + 1) • w657793 D b a :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem w924867 :
    w553713 Y₀ Y g d b₀ b = Submodule.span (Y.w667821 b) (Set.range (w191499 D b)) :=
  D.w711280 b

theorem w573766 :
    w334086 Y₀ Y g d b₀ b = Submodule.span (Y.w667821 b) (Set.range (w657793 D b)) :=
  D.w513246 b

variable {q : PrimeSpectrum (Y.w667821 b)} {v : Module.Basis (Fin (n + 1)) K (w849910 k K)}

theorem w072592 (i : Fin D.R) (l : Fin (Y.M + 1)) :
    aeval Y.x (D.σ i l) / Y.x b ^ D.e =
      ∑ m, v.repr (w191499 D b i) m * (w063778 (v m) (Y.x l) / Y.x b) := by
  have hxb := Y.x_ne b
  have h2 : w997783 (Y.x l) (w191499 D b i) =
      ∑ m, v.repr (w191499 D b i) m * w063778 (v m) (Y.x l) := by
    conv_lhs => rw [← v.sum_repr (w191499 D b i)]
    simp only [map_sum, map_smul, w860956, smul_eq_mul]
  have he : Y.x b ^ D.e = Y.x b ^ (D.e - 1) * Y.x b := by
    rw [← pow_succ, Nat.sub_add_cancel D.w473216]
  rw [D.w157659, ← w860956, w049790 D b i, map_smul, h2, he, smul_eq_mul,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

theorem w040107 (i : Fin D.R) (a : Fin D.P) :
    aeval Y.x (D.θ i a) / Y.x b ^ (D.e + D.kf) =
      ∑ m, v.repr (w191499 D b i) m * w657793 D b a (v m) := by
  have hxb := Y.x_ne b
  have h2 : w657793 D b a (w191499 D b i) =
      ∑ m, v.repr (w191499 D b i) m * w657793 D b a (v m) := by
    conv_lhs => rw [← v.sum_repr (w191499 D b i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have he : Y.x b ^ (D.e + D.kf) = Y.x b ^ (D.kf + 1) * Y.x b ^ (D.e - 1) := by
    rw [← pow_add]
    congr 1
    have := D.w473216
    omega
  rw [D.w132438, w798059 D b a, w049790 D b i, LinearMap.smul_apply, map_smul, h2, he,
    smul_eq_mul, smul_eq_mul]
  field_simp

variable {z : Fin n → K} {a : Fin n → ℕ} {w806956 : Fin n → Derivation k K K}

theorem w049132 (w573381 : ⇑v = w390847 (w112940 z a) w806956 (Y.x b)) (c : Fin D.P) :
    aeval Y.x (D.u c) / Y.x b ^ (D.kf + 1) = w657793 D b c (v 0) := by
  have hxb := Y.x_ne b
  rw [D.w197113, w798059 D b c, w573381]
  simp only [w390847, Fin.cons_zero, LinearMap.smul_apply, smul_eq_mul]
  field_simp

theorem w729367 (w573381 : ⇑v = w390847 (w112940 z a) w806956 (Y.x b)) (l : Fin (Y.M + 1)) :
    w063778 (v 0) (Y.x l) / Y.x b = Y.x l / Y.x b := by
  rw [w573381]
  simp [w390847, w063778]

theorem w326650 (w573381 : ⇑v = w390847 (w112940 z a) w806956 (Y.x b)) (m : Fin n)
    (l : Fin (Y.M + 1)) :
    w063778 (v m.succ) (Y.x l) / Y.x b = w112940 z a m * w806956 m (Y.x l / Y.x b) := by
  have hxb := Y.x_ne b
  rw [w573381, Derivation.leibniz_div]
  simp only [w390847, Fin.cons_succ, w063778, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

section Regular

variable (ht : ∀ m, ∃ t : Y.w667821 b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ w553713 Y₀ Y g d b₀ b)
  (hreg : ∀ w ∈ w553713 Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.w461946 b q)

include hreg in
theorem w299661 (i : Fin D.R) (m : Fin (n + 1)) :
    v.repr (w191499 D b i) m ∈ Y.w461946 b q :=
  hreg _ (w499347 D b i) m

include ht in
theorem w090336 (c : Fin D.P) (m : Fin (n + 1)) :
    w657793 D b c (v m) ∈ Y.w461946 b q := by
  obtain ⟨t, w710418, htv⟩ := ht m
  refine ⟨t, w710418, ?_⟩
  have := w639989.mp (w945735 D b c) _ htv
  simpa only [map_smul, smul_eq_mul] using this

include ht in
theorem w952464 (m : Fin (n + 1)) (l : Fin (Y.M + 1)) :
    w063778 (v m) (Y.x l) / Y.x b ∈ Y.w461946 b q := by
  obtain ⟨t, w710418, htv⟩ := ht m
  refine ⟨t, w710418, ?_⟩
  have := w054841 htv l
  rw [← w860956, map_smul, smul_eq_mul, w860956, mul_div_assoc] at this
  exact this

include ht in
theorem w270979 (m : Fin (n + 1)) : ∃ t : Y.w667821 b, t ∉ q.asIdeal ∧
    ∃ r : Fin D.R → Y.w667821 b, ∀ m', ∑ i, (r i : K) * v.repr (w191499 D b i) m' =
      if m = m' then (t : K) else 0 := by
  obtain ⟨t, w710418, htv⟩ := ht m
  rw [w924867 D b] at htv
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.w667821 b)).mp htv
  refine ⟨t, w710418, r, fun m' => ?_⟩
  have := congrArg (fun w => v.repr w m') hr
  simp only [map_sum, Subalgebra.smul_def, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

include hreg in
theorem w668419 : ∃ t : Y.w667821 b, t ∉ q.asIdeal ∧ ∀ m, ∃ r : Fin D.P → Y.w667821 b,
    ∀ m', ∑ c, (r c : K) * w657793 D b c (v m') = if m' = m then (t : K) else 0 := by
  classical
  have hP := fun i m => w299661 D b hreg i m
  choose s hsq hsP using hP
  let t : Y.w667821 b := ∏ i, ∏ m, s i m
  have w710418 : t ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    obtain ⟨m, -, hm⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact hsq i m hm
  have htP : ∀ i m, (t : K) * v.repr (w191499 D b i) m ∈ Y.w667821 b := by
    intro i m
    obtain ⟨c, hc⟩ : s i m ∣ t :=
      (Finset.dvd_prod_of_mem (fun m => s i m) (Finset.mem_univ m)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ m, s i m) (Finset.mem_univ i))
    rw [hc, Subalgebra.coe_mul, mul_comm (s i m : K), mul_assoc]
    exact mul_mem c.2 (hsP i m)
  refine ⟨t, w710418, fun m => ?_⟩
  have w365541 : (t : K) • v.coord m ∈ w334086 Y₀ Y g d b₀ b := by
    rw [w639989]
    intro w hw
    rw [w924867 D b] at hw
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.w667821 b)).mp hw
    simp only [LinearMap.smul_apply, map_sum, Subalgebra.smul_def, map_smul,
      Module.Basis.coord_apply, smul_eq_mul]
    exact sum_mem fun i _ => mul_mem (r i).2 (htP i m)
  rw [w573766 D b] at w365541
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.w667821 b)).mp w365541
  refine ⟨r, fun m' => ?_⟩
  have := congrArg (fun f : Module.Dual K (w849910 k K) => f (v m')) hr
  simp only [LinearMap.sum_apply, Subalgebra.smul_def, LinearMap.smul_apply,
    smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

end Regular

end w439130.w772194.v795747.w337283
