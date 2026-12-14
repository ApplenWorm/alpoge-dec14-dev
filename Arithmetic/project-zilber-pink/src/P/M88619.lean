import P.M31849
import P.M50669
import P.M12715
import P.M62028

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w123324
open Matrix L
open w692049 (w962158)
open W (w039537 v699051)
section
variable {n : ℕ} {L : w148367 n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g z : w427199 n R}
theorem w600122 (x : w295602 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem v337269 {a b : Type} [Fintype b] (g : Matrix a b R) (x : b → R) : f ∘ (g *ᵥ x) = g.map f *ᵥ (f ∘ x) :=
  funext fun i => f.map_mulVec g x i
theorem w216438 (i : Fin n) : ad L R (Pi.single i 1) = (L.c i).map Int.cast := by simp [ad, Pi.single_apply, ite_smul]
theorem w883293 (h : w954675 L g) : w954675 L (g.map f) := fun x => by
  have e : ∀ i, g.map f * w447472 L S (Pi.single i 1) = w447472 L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg (·.map f) (h (Pi.single i 1))
    simp only [Matrix.map_mul, w600122, v337269] at this
    rwa [show f ∘ Pi.single i 1 = (Pi.single i 1 : w295602 n S) from funext fun k => by simp [Pi.single_apply]] at this
  rw [w945512, w945512, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem w033987 (i : Function.Injective f) (h : w954675 L (g.map f)) : w954675 L g := fun x => map_injective i (by
  simp only [Matrix.map_mul, w600122, v337269]; exact h _)
theorem w225000 : (∀ x, z * ad L R x = ad L R x * z) ↔ ∀ i, z * (L.c i).map Int.cast = (L.c i).map Int.cast * z :=
  ⟨fun h i => by rw [← w216438]; exact h _, fun h x => by
    simp only [ad, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]⟩
theorem w639645 (h : ∀ x, z * ad L R x = ad L R x * z) : ∀ x, z.map f * ad L S x = ad L S x * z.map f := w225000.2 fun i => by
  rw [show (L.c i).map (Int.cast : ℤ → S) = ((L.c i).map Int.cast).map f from Matrix.ext fun _ _ => (map_intCast f _).symm,
    ← Matrix.map_mul, w225000.1 h, Matrix.map_mul]
theorem w277943 (h : ∀ x, z * ad L R x = ad L R x * z) (a : w295602 n R) : ad L R (z *ᵥ a) = z * ad L R a := w307637 fun u y => by
  rw [w605519, mulVec_mulVec, ← h y, ← mulVec_mulVec, w605519 y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem w219475 (h : ∀ x, z * ad L R x = ad L R x * z) : zᵀ * w825663 L R = w825663 L R * z := w307637 fun u y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079, w277943 h, w277943 h, h, mul_assoc]
end
section
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {v : Val K} {r s b : ℝ} {g k : GL (Fin n) K} {ι κ : Type}
theorem w306240 : g ∈ G L K ↔ w954675 L g.1 ∧ ∀ z ∈ w481399 L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨((Submonoid.mem_units_iff _ _).1 h.1).1, ((Submonoid.mem_units_iff _ _).1 h.2).1⟩, fun h =>
    ⟨(Submonoid.mem_units_iff _ _).2 ⟨h.1, h.1.v308409 g.mul_inv⟩, (Submonoid.mem_units_iff _ _).2
      ⟨h.2, fun z a => Commute.units_inv_right (h.2 z a)⟩⟩⟩
theorem w867180 {A : Matrix ι κ K} (a : w779333 v r A) (h : r ≤ s) : w779333 v s A := fun i j => (a i j).trans h
theorem w612345 {A : Matrix ι κ K} (a : w779333 v r A) : w779333 v r (-A) := fun i j => (v.ν.map_neg _).trans_le (a i j)
theorem w273962 [Finite κ] {A : w427199 n K} {X Y : Matrix (Fin n) κ K} (a : w779333 v r (A - 1)) (w575353 : 0 ≤ r) (r1 : r < 1) (e : A * X = Y)
    (y : w779333 v s Y) : w779333 v s X := fun i j => by
  haveI : Nonempty (Fin n × κ) := ⟨(i, j)⟩
  obtain ⟨⟨p, q⟩, m⟩ := Finite.exists_max fun x : Fin n × κ => v.ν (X x.1 x.2)
  have o := v.ν.nonneg (X p q)
  have t : w779333 v (max s (r * v.ν (X p q))) (Y + -((A - 1) * X)) := (w867180 y le_sup_left).add
    (w612345 (w867180 (a.mul (fun i j => m (i, j)) w575353 o) le_sup_right))
  rw [Matrix.sub_mul, Matrix.one_mul, e, neg_sub, add_sub_cancel] at t
  exact (m (i, j)).trans ((le_max_iff.1 (t p q)).elim id fun c => le_trans (by nlinarith) ((v.ν.nonneg _).trans (y i j)))
theorem w936276 (h : k ∈ w943703 L v r) : k ∈ G L K := h.1
theorem w824847 (h : k ∈ w943703 L v r) : w488775 v 1 k := ⟨((Submonoid.mem_units_iff _ _).1 h.2).1.1, ((Submonoid.mem_units_iff _ _).1 h.2).2.1⟩
theorem w526550 (h : k ∈ w943703 L v r) (w575353 : 0 ≤ r) : w779333 v r (k.1 - 1) :=
  w867180 ((Submonoid.mem_units_iff _ _).1 h.2).1.2 (abs_of_nonneg w575353).le
theorem w944175 {A : w427199 n K} (p : w779333 v r (A - 1)) (r1 : r ≤ 1) : w779333 v 1 A := by simpa using (w867180 p r1).add w770000
theorem w364907 (w575353 : 0 ≤ r) (r1 : r ≤ 1) (a : k ∈ G L K) (p : w779333 v r (k.1 - 1)) (q : w779333 v 1 k⁻¹.1) : k ∈ w943703 L v r :=
  ⟨a, (Submonoid.mem_units_iff _ _).2 ⟨⟨w944175 p r1, w867180 p (le_abs_self r)⟩, q, by
    have := q.mul (w612345 p) one_pos.le w575353
    rw [neg_sub, mul_sub, mul_one, k.inv_mul, one_mul] at this
    exact w867180 this (le_abs_self r)⟩⟩
theorem w530722 (w575353 : 0 ≤ r) (h : r ≤ s) (s1 : s ≤ 1) : w943703 L v r ≤ w943703 L v s := fun _ a =>
  w364907 (w575353.trans h) s1 (w936276 a) (w867180 (w526550 a w575353) h) (w824847 a).2
theorem w019074 (a : g ∈ G L K) (p : w488775 v b g) (w277002 : 0 ≤ b) (h : k ∈ w943703 L v r) (w575353 : 0 ≤ r) (e : b * r * b ≤ s) (s1 : s ≤ 1) :
    g⁻¹ * k * g ∈ w943703 L v s := by
  have t : ∀ k ∈ w943703 L v r, w779333 v s ((g⁻¹ * k * g).1 - 1) := fun k h => by
    have := (p.2.mul (w526550 h w575353) w277002 w575353).mul p.1 (mul_nonneg w277002 w575353) w277002
    rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
    exact w867180 this e
  refine w364907 (le_trans (by positivity) e) s1 (mul_mem (mul_mem (inv_mem a) (w936276 h)) a) (t k h) ?_
  rw [show (g⁻¹ * k * g)⁻¹ = g⁻¹ * k⁻¹ * g by group]
  exact w944175 (t _ (inv_mem h)) s1
theorem w267958 (p : w488775 v r g) (q : w488775 v s k) (w575353 : 0 ≤ r) (s0 : 0 ≤ s) : w488775 v (r * s) (g * k) :=
  ⟨p.1.mul q.1 w575353 s0, mul_comm s r ▸ q.2.mul p.2 s0 w575353⟩
theorem w974903 (p : w488775 v r g) : w488775 v r g⁻¹ := ⟨p.2, p.1⟩
variable [CharZero K]
theorem w680892 {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) {a c : w427199 n K} (p : a ∈ w481399 L K) (q : c ∈ w481399 L K) : a * c = c * a :=
  ((isUnit_iff_isUnit_det _).2 (w084195 w513829).isUnit).mul_left_cancel (by
    rw [← w219475 (z := a * c) fun x => by rw [mul_assoc, q, ← mul_assoc, p, mul_assoc], transpose_mul, mul_assoc, w219475 p,
      ← mul_assoc, w219475 q, mul_assoc])
theorem w498036 {g : w476069 n} (h : g ∈ G L ℚ) : GeneralLinearGroup.map (Rat.castHom K) g ∈ G L K :=
  w306240.2 ⟨w883293 _ (w306240.1 h).1, fun z a => Matrix.ext fun i j => sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have u : ∀ (q : ℚ) x, φ (q * x) = q * φ x := fun q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
    have p : ∀ A : w427199 n ℚ, (A.map (Rat.castHom K) * z).map φ = A * z.map φ ∧ (z * A.map (Rat.castHom K)).map φ = z.map φ * A := fun A =>
      ⟨Matrix.ext fun i j => by simp [mul_apply, u], Matrix.ext fun i j => by simp [mul_apply, mul_comm (z _ _), mul_comm (φ _), u]⟩
    have := (w306240.1 h).2 (z.map φ) fun x => by rw [← (p _).1, ← (p _).2, w600122, a]
    rw [← (p _).1, ← (p _).2] at this
    rw [map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)⟩
end
theorem w818450 {ι κ : Type} {l : ℕ} [Fact l.Prime] (c : ℚ) (B : Matrix ι κ ℤ) :
    w779333 (w972854 l) ‖(c : ℚ_[l])‖ ((c • B.map Int.cast : Matrix ι κ ℚ).map (Rat.castHom _)) := fun i j => by
  change ‖((c * (B i j : ℚ) : ℚ) : ℚ_[l])‖ ≤ _
  rw [Rat.cast_mul, norm_mul, Rat.cast_intCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
theorem w842970 {ι κ : Type} {A : Matrix ι κ ℚ} (c : ℚ) (c0 : c ≠ 0) {r : w682678 → ℝ} (e : ∀ l : w682678, ‖(c : ℚ_[l])‖ = r l) :
    (∀ l : w682678, w779333 (w972854 l) (r l) (A.map (Rat.castHom _))) ↔ ∃ B : Matrix ι κ ℤ, c • B.map Int.cast = A := by
  refine ⟨fun h => ⟨fun i j => (A i j / c).num, Matrix.ext fun i j => ?_⟩, fun ⟨B, h⟩ l => h ▸ e l ▸ w818450 c B⟩
  have : (A i j / c).den = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a => a.coprime_iff_not_dvd.1
    (@w993876 p ⟨a⟩ _ (by
      rw [Rat.cast_div, norm_div]; exact div_le_one_of_le₀ ((h ⟨p, a⟩ i j).trans_eq (e ⟨p, a⟩).symm) (norm_nonneg _)))
  change c * ((A i j / c).num : ℚ) = _
  rw [(Rat.den_eq_one_iff _).1 this, mul_div_cancel₀ _ c0]
section
variable {n : ℕ} {g : w476069 n} {M : ℕ}
theorem w229601 {K : Type} [Field K] [CharZero K] (A : w427199 n ℚ) : A.map (Rat.castHom K) - 1 = (A - 1).map (Rat.castHom K) := by
  have := (Rat.castHom K).mapMatrix.map_sub A 1
  rw [map_one] at this
  exact this.symm
theorem w039603 (m : 0 < M) : (∀ l : w682678, w488775 (w972854 l) ‖(M : ℚ_[l])‖⁻¹ (w733344 l g)) ↔ w962158 M g.1 := by
  have m0 : (M : ℚ) ≠ 0 := by positivity
  have t := fun A : w427199 n ℚ => w842970 (A := A) (M : ℚ)⁻¹ (inv_ne_zero m0) (r := fun l => ‖(M : ℚ_[l])‖⁻¹) fun l => by simp
  simp only [inv_smul_eq_iff₀ m0] at t
  refine (forall_and.trans ((t g.1).and (t g⁻¹.1))).trans ?_
  rw [w962158, ← coe_units_inv]
  exact ⟨fun ⟨⟨A, a⟩, B, b⟩ => ⟨m, ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero, A, B, a, b⟩, fun ⟨_, _, A, B, a, b⟩ => ⟨⟨A, a⟩, B, b⟩⟩
theorem w828102 (g : w476069 n) : ∃ N, w962158 N g.1 := by
  have e : ∀ (z : w427199 n ℚ) (k : ℕ), w692049.w277309 ((k : ℤ) • z.num) = ((k * z.den : ℕ) : ℚ) • z := fun z k => Matrix.ext fun i j => by
    have d : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    rw [Matrix.smul_apply, ← z.num_div_den, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ d]
    exact (Int.cast_mul _ _).trans (by rw [Int.cast_natCast])
  exact ⟨_, Nat.pos_of_ne_zero (mul_ne_zero g.1⁻¹.den_ne_zero g.1.den_ne_zero), ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero,
    _, _, e _ _, mul_comm g.1.den _ ▸ e _ _⟩
theorem w447223 {q l : ℕ} [Fact l.Prime] {α : w427199 n ℚ} (h : w692049.Eqv q M α 1) (c : l.Coprime q) :
    w779333 (w972854 l) ‖(M : ℚ_[l])‖ (α.map (Rat.castHom _) - 1) := by
  obtain ⟨j, A, e⟩ := h
  have q0 : (q : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by rintro h; simp [Nat.cast_eq_zero.1 h, (Fact.out : l.Prime).ne_one] at c)
  rw [w229601, (eq_inv_smul_iff₀ q0).2 e, smul_smul]
  exact w867180 (w818450 _ A) (by simp [Padic.norm_natCast_eq_one_iff.2 c])
theorem w528135 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (x : w295602 c ℝ) :
    w039537 (α * β) x = w039537 α (w039537 β x) := (congrArg (· *ᵥ x) (w932100 α β)).trans (mulVec_mulVec _ _ _).symm
theorem w288143 (x : w295602 n ℝ) : w039537 1 x = x := (congrArg (· *ᵥ x) w261683).trans (one_mulVec x)
theorem w562879 (γ : w473129 n) (x : w295602 n ℝ) : w039537 (w858857 γ).1 x = v089970 γ x := congrArg (· *ᵥ x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
end
variable {D : w063846} {g : w476069 D.n} {M : ℕ}
theorem w813647 (p : ℕ) [Fact p.Prime] (w042049 : 3 ≤ p) (h : w954675 D.L g.1) (a : w779333 (w972854 p) ‖(p : ℚ_[p])‖ ((w733344 p g).1 - 1)) : g ∈ G D.L ℚ := by
  have c : ∀ z, z ∈ Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ)) ↔ z ∈ w481399 D.L ℚ := fun z =>
    ⟨fun a x => (a _ ⟨x, rfl⟩).symm, fun a _ ⟨x, e⟩ => e ▸ (a x).symm⟩
  refine w306240.2 ⟨h, fun z m => ((Units.mul_inv_eq_iff_eq_mul g).1 (w199536 (fun a p b q => w680892 D.mem ((c a).1 p) ((c b).1 q))
    (fun z m o => ?_) (fun z m => (c _).2 fun x => ?_) w042049 w793917 (fun i j => ?_)
    (w273962 a (norm_nonneg _) Padic.norm_p_lt_one (w733344 p g).mul_inv w770000) z ((c z).2 m))).symm⟩
  · have u := w639645 (Rat.castHom ℝ) ((c z).1 m)
    have := w379283 D.mem.2 (z := z.map (Rat.castHom ℝ)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, w219475 u, mul_assoc, mul_assoc,
        ((Commute.one_right _).add_right ((Commute.pow_right (u _) 2).smul_right _)).eq])
      fun e => o (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j))
    rw [← Matrix.map_mul, show ((z * z).map (Rat.castHom ℝ)).trace = ((z * z).trace : ℚ) by simp [trace]] at this
    exact_mod_cast this
  · rw [← one_mulVec x, ← g.mul_inv, ← mulVec_mulVec, h.w819044 g.mul_inv]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc z, (c z).1 m, mul_assoc]
  · have := a i j
    change ‖(((p : ℚ)⁻¹ * (g.1 - 1) i j : ℚ) : ℚ_[p])‖ ≤ 1
    rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ ((congrArg norm (congrFun₂ (w229601 g.1) i j)).symm.trans_le this) (norm_nonneg _)
theorem w911639 (h : w954675 D.L g.1) {x} (a : x ∈ D.X) (b : w039537 g.1 x ∈ D.X) : D.Hom D g.1 := ⟨h, fun y c => by
  rw [w063846.X, v202846, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (w039537 g.1) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn (F := w715738 D.L) ⟨x, a, rfl⟩ (Set.image_subset_iff.2 fun z m =>
      (w883293 (Rat.castHom ℝ) h).w715738 (GeneralLinearGroup.map (Rat.castHom ℝ) g).mul_inv (connectedComponentIn_subset _ _ m)) ⟨y, c, rfl⟩⟩
theorem w813625 : g ∈ Q D ↔ g ∈ G D.L ℚ ∧ D.Hom D g.1 := and_congr_right' ⟨fun h => by
  have o : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨fun x => by simp, fun y a => (congrArg (· ∈ D.X) (w288143 y)).mpr a⟩
  | mul a b _ _ p q => exact ⟨w954675.mul p.1 q.1, fun y c => (congrArg (· ∈ D.X) (w528135 a.1 b.1 y)).mpr (p.2 _ (q.2 y c))⟩
  | inv a _ p => exact w911639 (w954675.v308409 p.1 a.mul_inv) (p.2 _ o) ((congrArg (· ∈ D.X)
      ((w528135 a⁻¹.1 a.1 _).symm.trans (by rw [a.inv_mul, w288143]))).mpr o), fun h => Subgroup.subset_closure h⟩
theorem w790924 (h : g ∈ Q D) {x} (a : x ∈ D.X) : w039537 g.1 x ∈ D.X := (w813625.1 h).2.2 x a
theorem w645347 (h : g ∈ Q D) (l : ℕ) [Fact l.Prime] : w733344 l g ∈ G D.L ℚ_[l] := w498036 h.1
theorem w257436 (m : 0 < M) (w894543 : 3 ∣ M) :
    g ∈ (D.w499190 M).map w858857 ↔ g ∈ Q D ∧ ∀ l : w682678, w733344 l g ∈ w943703 D.L (w972854 l) ‖(M : ℚ_[l])‖ := by
  have t := fun A : w427199 D.n ℚ => w842970 (A := A) M (by positivity) (r := fun l => ‖(M : ℚ_[l])‖) fun l => by simp
  have u := fun A : w427199 D.n ℚ => w842970 (A := A) 1 one_ne_zero (r := fun _ => 1) fun l => by simp
  have w : ∀ γ : w473129 D.n, w217210 M γ.1 1 ↔ ∀ l : w682678, w779333 (w972854 l) ‖(M : ℚ_[l])‖ ((w733344 l (w858857 γ)).1 - 1) := fun γ => by
    refine Iff.trans ?_ ((t ((w858857 γ).1 - 1)).symm.trans (forall_congr' fun l => by rw [← w229601]; rfl))
    have e : ∀ i j, ((w858857 γ).1 - 1) i j = ((γ.1 - 1) i j : ℤ) := fun i j => by
      simp only [Matrix.sub_apply, one_apply]; push_cast; rfl
    refine ⟨fun h => ?_, fun ⟨B, h⟩ i j => ⟨B i j, ?_⟩⟩
    · choose B h using h
      exact ⟨of B, Matrix.ext fun i j => by simp [e, h]⟩
    · exact_mod_cast (show (M : ℚ) * (B i j : ℚ) = _ from (congrFun₂ h i j).trans (e i j)).symm
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    obtain ⟨a, b⟩ := ((w229411 D M).1 γ).1 h
    have q : w858857 γ ∈ Q D := w813625.2 ⟨w813647 3 le_rfl (w787498 a) (w867180 ((w γ).1 b ⟨3, Nat.prime_three⟩) (w709720 w894543)), ((w229411 D M).2 γ a).2.2⟩
    exact ⟨q, fun l => w364907 (norm_nonneg _) (w539718 M) (w645347 q l) ((w γ).1 b l) ((u (w858857 γ⁻¹).1).2 ⟨_, one_smul _ _⟩ l)⟩
  · obtain ⟨A, p⟩ := (u g.1).1 fun l => (w824847 (b l)).1
    obtain ⟨B, q⟩ := (u g⁻¹.1).1 fun l => (w824847 (b l)).2
    rw [one_smul] at p q
    have e : A * B = 1 := map_injective (Int.cast_injective (α := ℚ)) ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ _ p q).trans (g.mul_inv.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)))
    obtain ⟨γ, rfl⟩ : ∃ γ, w858857 γ = g := ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, Units.ext p⟩
    refine ⟨γ, Subgroup.subset_closure ⟨⟨w033987 (Int.castRingHom ℚ) Int.cast_injective (w813625.1 a).2.1, Set.Subset.antisymm
      (Set.image_subset_iff.2 fun y c => ?_) fun y c => ⟨_, w790924 (inv_mem a) c, ?_⟩⟩, (w γ).2 fun l => w526550 (b l) (norm_nonneg _)⟩, rfl⟩
    · exact (w562879 γ y ▸ w790924 a c :)
    · rw [← w562879, ← w528135, Units.mul_inv, w288143]
theorem w502056 (p : ℕ) [Fact p.Prime] (w042049 : 3 ≤ p) {q : ℕ} {α : w427199 D.n ℚ} (h : D.Hom D α) (c : p.Coprime q) (d : p ∣ M)
    (e : w692049.Eqv q M α 1) : ∃ g ∈ Q D, g.1 = α := by
  have a := w867180 (w447223 e c) (w709720 d)
  obtain ⟨g, rfl⟩ : IsUnit α := (isUnit_iff_isUnit_det _).2 <| Ne.isUnit fun o => by
    obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 o
    refine x0 (funext fun i => (Rat.cast_eq_zero (α := ℚ_[p])).1 (norm_le_zero_iff.1 (w273962 (X := fun i (_ : Unit) => (x i : ℚ_[p])) (Y := 0) a
      (norm_nonneg _) Padic.norm_p_lt_one (Matrix.ext fun i _ => ?_) (fun _ _ => (w972854 p).ν.map_zero.le) i ())))
    exact ((Rat.castHom ℚ_[p]).map_mulVec α x i).symm.trans (by simp [hx])
  exact ⟨g, w813625.2 ⟨w813647 p w042049 h.1 a, h⟩, rfl⟩
theorem w159169 : w078328 := fun _ => ⟨fun g h => ⟨fun _ => w498036 h, w813625.trans ⟨fun a => ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _),
  rfl, a.2⟩, fun a => ⟨h, a.2.2⟩⟩, fun ⟨_, a, b⟩ => w813625.2 ⟨h, w911639 (w306240.1 h).1 a b⟩⟩, fun _ _ m => ⟨w039603 m, w257436 m⟩,
  fun _ _ h c => w502056 3 le_rfl h c.symm dvd_rfl⟩
theorem w597550 (h : v699051 D) : E.w102596 D := fun a p => by
  let U : w508236 D.n := ⟨⟨⟨{a | ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 a = 0}, fun p q y c => by rw [w969224, mulVec_add, p y c, q y c, add_zero]⟩,
    fun y _ => by rw [show w729349 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]⟩, fun c a p y d => by
      rw [show w729349 (c • a) = (c : ℝ) • w729349 a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, p y d, smul_zero]⟩
  refine (h.2 U fun x a p y c => ?_).elim (fun e => e.le p) fun e => absurd (w128633 D.mem (w307637 fun u x => ?_)) h.1
  · have := w244202 (ad D.L ℝ (w729349 x)) ((ad D.L ℝ (w729349 a)).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun t => by
      rw [← w758509]; exact (w605519 _ _).trans (neg_eq_zero.2 (p _ (w421469 _ c)))
    replace this : ad D.L ℝ (ad D.L ℝ (w729349 x) *ᵥ y) *ᵥ w729349 a = 0 := (w605519 _ _).trans (neg_eq_zero.2 this)
    rwa [w343292, sub_mulVec, ← mulVec_mulVec, p y c, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec, w412362] at this
  · rw [w922871 (W := ⊥) (U := ⊤) (fun x m => e.ge m _ (mem_connectedComponentIn D.mem)) x w889875, zero_mulVec]
abbrev w990568 (D : w063846) (M : ℕ) (l : ℕ) [Fact l.Prime] := w943703 D.L (w972854 l) ‖(M : ℚ_[l])‖
section
variable {N l : ℕ} [Fact l.Prime] {g k : w872068 D.n l}
theorem w331993 (h : M ∣ N) : w990568 D N l ≤ w990568 D M l := w530722 (norm_nonneg _) (w709720 h) (w539718 M)
theorem w823042 (n : 0 < N) (a : g ∈ G D.L ℚ_[l]) (p : w488775 (w972854 l) ‖(N : ℚ_[l])‖⁻¹ g) (h : k ∈ w990568 D (M * N ^ 2) l) :
    g⁻¹ * k * g ∈ w990568 D M l := w019074 a p (by positivity) h (norm_nonneg _) (by
  have := (w285094 (p := l) n).ne'
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; apply le_of_eq; field_simp) (w539718 M)
end
end w581521.w608183.w123324
