import P.M94474
import P.M53712
import P.M58449
import P.M45529

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset Complex Filter Topology w581521.L
open w240050 (w151962)
open v783488.w851393 (w579066 w096610 w778835 shift w736555 w366738 w669798 w959996 w243478 w843047)
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {n n' : ℕ} (c : v405338 μ n) {y : w295602 D.n ℝ} {x : w295602 D.n ℂ}

theorem w930776 (h : y ∈ D.X) {u z : w295602 D.n ℂ} (a : D.w046811 y *ᵥ u = -I • u) (b : D.w046811 y *ᵥ z = -I • z) : ad D.L ℂ u *ᵥ z = 0 :=
  w579066 (E := (D.w046811 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) w096610 (w778835 (w959996 h)) (shift a) b
theorem w949233 (p : Fin K.N) : D.w046811 D.y₀ *ᵥ K.Bᵀ p = -I • K.Bᵀ p := by
  have := v783488.w505966.w085891 K.tow122178 (Pi.single p 1)
  rwa [mulVec_single_one] at this
theorem v248192 (s : Fin K.N → μ.M) (a : μ.M) :
    ∑ p, s p * μ.ξ (K.Bᵀ p) a = ∑ i, (∑ p, s p * μ.ξ (K.Bᵀ p) (c.t i)) * c.δ i a := by
  simp only [c.ch _ a, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
theorem w303268 (c' : v405338 μ n') (j : Fin n') (a : μ.M) : c'.δ j a = ∑ i, c'.δ j (c.t i) * c.δ i a := by
  rw [c'.sp j a, v248192 c]
  simp only [← c'.sp]
theorem w406122 (i j : Fin n) (a : μ.M) : c.δ i (c.δ j a) = c.δ j (c.δ i a) := by
  have e : ∀ i j a, c.δ i (c.δ j a) = ∑ p, c.δ i (c.δ j (μ.v p)) * μ.ξ (K.Bᵀ p) a +
      ∑ p, ∑ q, c.δ j (μ.v p) * c.δ i (μ.v q) * μ.ξ (K.Bᵀ q) (μ.ξ (K.Bᵀ p) a) := fun i j a => by
    rw [c.sp j a, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Derivation.leibniz, c.sp i (μ.ξ _ _), smul_eq_mul, smul_eq_mul, mul_sum, add_comm, mul_comm]
    simp only [mul_assoc]
  have k : ∀ a, c.δ i (c.δ j a) - c.δ j (c.δ i a) =
      ∑ p, (c.δ i (c.δ j (μ.v p)) - c.δ j (c.δ i (μ.v p))) * μ.ξ (K.Bᵀ p) a := fun a => by
    rw [e i j a, e j i a, sum_comm]
    simp only [sub_mul, sum_sub_distrib]
    refine (congrArg (_ + · - _) (sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_)).trans (add_sub_add_right_eq_sub _ _ _)
    have := μ.w059037 (K.Bᵀ p) (K.Bᵀ q) a
    rw [w930776 w964983.P.w350410 (w949233 p) (w949233 q), map_zero, Derivation.zero_apply, neg_zero, sub_eq_zero] at this
    rw [this, mul_comm (c.δ j _)]
  rw [← sub_eq_zero, k, v248192 c]
  simp [← k, c.dt, apply_ite (c.δ _)]

theorem w102136 : w108477 := fun D K μ n c => ⟨w406122 c, fun n' c' B h k => by
  have w942729 : ∀ {k} {b r}, b ∈ B → r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} →
      b • r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} := fun p q => Submodule.smul_mem _ (⟨_, p⟩ : B) q
  have w652651 : ∀ i (b : μ.M) (r : w295602 D.n μ.M), c.δ i ∘ (b • r) = b • c.δ i ∘ r + c.δ i b • r := fun i b r =>
    funext fun l => by simp [mul_comm]
  have up : ∀ k i, ∀ r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a},
      c.δ i ∘ r ∈ Submodule.span B {r | ∃ u a, u.length < k + 1 ∧ r = c.row u a} := fun k i r m => by
    induction m using Submodule.span_induction with
    | mem r a => obtain ⟨u, a, p, rfl⟩ := a; exact Submodule.subset_span ⟨i :: u, a, Nat.succ_lt_succ p, rfl⟩
    | zero => exact (congrArg (· ∈ _) (funext fun l => map_zero (c.δ i))).mpr (zero_mem _)
    | add r r' _ _ a b => exact (congrArg (· ∈ _) (funext fun l => map_add (c.δ i) _ _)).mpr (add_mem a b)
    | smul b r m a => exact (congrArg (· ∈ _) (w652651 i b r)).mpr (add_mem (w942729 b.2 a) (w942729 ((h i).1 _ b.2)
        (Submodule.span_mono (by rintro _ ⟨u, a, p, e⟩; exact ⟨u, a, p.trans k.lt_succ_self, e⟩) m)))
  induction k with
  | zero => exact fun w b => (congrArg (· ∈ _) (funext fun l => by simp [v405338.row, c.ch _ (c'.t b), mul_comm])).mpr (zero_mem _)
  | succ k ih =>
    intro w b
    refine (congrArg (· ∈ _) (funext fun l => ?_)).mpr (sum_mem (t := univ) fun i _ => w942729 ((h i).2 (w 0)).2 (add_mem
      (up k i _ (ih (fun j => w j.succ) b)) (sum_mem (t := univ) fun u : Fin k → Fin n => fun _ => sum_mem (t := univ) fun a _ =>
        w942729 ((h i).1 _ (B.mul_mem (B.prod_mem (t := univ) fun j _ => ((h (u j)).2 (w j.succ)).2) ((h a).2 b).1))
          (Submodule.subset_span ⟨List.ofFn u, a, by simp, rfl⟩))))
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, List.ofFn_succ, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_apply, show c'.row (_ :: _) b l = c'.δ (w 0) (c'.row _ b l) from rfl, w303268 c c', ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply, map_sub, map_sum, smul_eq_mul,
      show ∀ u a, c.row (i :: u) a l = c.δ i (c.row u a l) from fun _ _ => rfl, fun x u a => (c.δ i).leibniz x (c.row u a l)]
    rw [sub_add, mul_sub, ← sum_sub_distrib, mul_sum]
    refine congrArg _ (sum_congr rfl fun u _ => ?_)
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun a _ => by ring⟩

variable (μ y) in
def w820043 (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
section
variable (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem w820043.add (h : w820043 μ y a z) (h' : w820043 μ y a' z') : w820043 μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem w820043.mul (h : w820043 μ y a z) (h' : w820043 μ y a' z') : w820043 μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem w820043.const (z : ℂ) : w820043 μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem w820043.v665726 : w820043 μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ w820043.const hy 0
theorem w820043.v122109 : w820043 μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ w820043.const hy 1
theorem w820043.smul (s : ℂ) (h : w820043 μ y a z) : w820043 μ y (s • a) (s * z) := Algebra.smul_def s a ▸ (w820043.const hy s).mul hy h
theorem w820043.v480196 (h : w820043 μ y a z) : w820043 μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem w820043.v078602 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, w820043 μ y (a i) (z i)) (s : Finset ι) :
    w820043 μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact w820043.v665726 hy
  | cons i s m ih => rw [sum_cons, sum_cons]; exact (h i).add hy ih
theorem w820043.v227210 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, w820043 μ y (a i) (z i)) (s : Finset ι) :
    w820043 μ y (∏ i ∈ s, a i) (∏ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact w820043.v122109 hy
  | cons i s m ih => rw [prod_cons, prod_cons]; exact (h i).mul hy ih
theorem w820043.w151132 {ι : Type} [Fintype ι] {a b : ι → μ.M} (h : ∀ i, a i ∈ μ.O y ∧ w820043 μ y (b i) 0) : w820043 μ y (∑ i, a i * b i) 0 := by
  simpa using w820043.v078602 hy (fun i => w820043.mul hy ⟨(h i).1, rfl⟩ (h i).2) univ
theorem w320728 (h : a ∈ μ.O y) (x : w295602 D.n ℂ) : μ.ξ x a ∈ μ.O y := ((μ.hom y hy).2.2.2 a h).2.1 x
theorem w410652 (x : w295602 D.n ℂ) (p : Fin K.N) : w820043 μ y (μ.ξ x (μ.v p)) ((K.A *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x) p) := by
  have mv : ∀ {ι κ : Type} [Fintype κ] {S : Matrix ι κ μ.M} {S' : Matrix ι κ ℂ} {u u'}, (∀ i j, w820043 μ y (S i j) (S' i j)) →
      (∀ j, w820043 μ y (u j) (u' j)) → ∀ i, w820043 μ y ((S *ᵥ u) i) ((S' *ᵥ u') i) := fun h h' i =>
    w820043.v078602 hy (fun j => (h i j).mul hy (h' j)) univ
  have Z : ∀ i j, w820043 μ y (ad D.L μ.M (K.B.map (algebraMap ℂ μ.M) *ᵥ μ.v) i j) (ad D.L ℂ (D.co D.y₀ y) i j) := fun i j => by
    rw [← (K.bij.2 y hy).2.2, ad, ad, Matrix.sum_apply, Matrix.sum_apply]
    exact w820043.v078602 hy (fun k => (mv (fun i j => w820043.const hy (K.B i j)) (μ.hom y hy).2.1 k).mul hy
      ((congrArg (w820043 μ y · _) (map_intCast (algebraMap ℂ μ.M) (D.L.c k i j))).mp (w820043.const hy _))) univ
  have w040329 := fun j => w820043.const (μ := μ) hy (x j)
  rw [congrFun (μ.w139685 x) p, w063846.e2, w846479, neg_sq, sub_eq_add_neg]
  simp only [add_mulVec, one_mulVec, neg_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  exact mv (fun i j => w820043.const hy (K.A i j)) (fun j => ((w040329 j).add hy ((mv Z w040329 j).v480196 hy)).add hy
    (w820043.mul hy (by simpa only [map_inv₀, map_ofNat] using w820043.const (μ := μ) hy 2⁻¹) (mv Z (mv Z w040329) j))) p
end

theorem w737934 (w : List (Fin n)) (b : Fin n) (x : w295602 D.n ℂ) :
    c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = w.foldr (c.δ · ·) (μ.ξ x (c.t b)) := by
  induction w with
  | nil =>
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    exact (sum_congr rfl fun k _ => by rw [map_smul, Derivation.smul_apply, Algebra.smul_def, mul_comm]; rfl).trans
      (w264436 _ _ _).symm
  | cons i w ih =>
    rw [List.foldr_cons, ← ih, dotProduct, dotProduct, map_sum]
    exact sum_congr rfl fun k _ => by simp [v405338.row, mul_comm]
variable {c}
theorem w681320 (r : c.w799124 y) (w : List (Fin n)) {a : μ.M} (h : a ∈ μ.O y) : w.foldr (c.δ · ·) a ∈ μ.O y := by
  induction w with
  | nil => exact h
  | cons i w ih => exact (r.2 i).2 _ ih
theorem w616247 (r : c.w799124 y) (w : List (Fin n)) (b : Fin n) (k : Fin D.n) : c.row w b k ∈ μ.O y :=
  w681320 r w (w320728 r.1 (r.2 b).1 _)
theorem w409315 (r : c.w799124 y) (w : List (Fin n)) (b : Fin n) (x : w295602 D.n ℂ) :
    w820043 μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) ((μ.val y ∘ c.row w b) ⬝ᵥ x) :=
  w737934 c w b x ▸ w820043.v078602 r.1 (fun k => w820043.mul r.1 ⟨w616247 r w b k, rfl⟩ (w820043.const r.1 (x k))) univ
theorem w515963 (r : c.w799124 y) {k : ℕ} : c.w933120 y k x ↔ ∀ (w : List (Fin n)) b, w.length ≤ k →
    w820043 μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) 0 :=
  forall₃_congr fun w b _ => ⟨fun e => e ▸ w409315 r w b x, fun e => (w409315 r w b x).2.symm.trans e.2⟩

variable (ch : N.w722121) (w109143 : N.w781405)
include ch w109143
theorem w036984 (hy : y ∈ D.X) : D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := by
  have m := w964983.P.w171605 ch w109143 hy
  have i := mul_nonsing_inv _ m.u
  have p := (((ch D).1 _ w964983.P.w350410).2 y hy).1
  rw [← inv_eq_left_inv (v783488.w851393.w116488 D.mem (p ▸ w736555 D.mem _))]
  have k : ∀ u z, v783488.w505966.v027078 D (w964983.P.E D y *ᵥ u) z = v783488.w505966.v027078 D u ((w964983.P.E D y)⁻¹ *ᵥ z) := fun u z => by
    conv_lhs => rw [← one_mulVec z, ← i, ← mulVec_mulVec, v783488.w505966.w156724, w954675.w825663 (w964983.P.w667821 ch w109143 hy).1.2 i]
    exact (toBilin'_apply' _ _ _).symm
  have nd : ∀ z, (∀ u, v783488.w505966.v027078 D u z = 0) → z = 0 := fun z h => eq_zero_of_mulVec_eq_zero (w084195 D.mem) (funext fun j =>
    (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (h _)))
  refine ⟨fun h => nd _ fun u => ?_, fun h => nd _ fun u => ?_⟩
  · rw [v783488.w505966.w201046, ← mul_nonsing_inv_cancel_left _ (D.v132842 y) m.u, ← m.b, ← mulVec_mulVec, k, ← mulVec_mulVec,
      ← v783488.w505966.w201046, h, map_zero]
  · rw [v783488.w505966.w201046, ← k, mulVec_mulVec, ← m.a, ← mulVec_mulVec, ← v783488.w505966.w201046, h, map_zero]
theorem w684590 (hy : y ∈ D.X) : (∀ a ∈ μ.O y, w820043 μ y (μ.ξ x a) 0) ↔ D.pm y *ᵥ x = 0 := by
  rw [← w036984 ch w109143 hy, ← K.w085426.2, ← mulVec_mulVec]
  refine ⟨fun h => by rw [funext fun p => (w410652 hy x p).2.symm.trans (h _ ((μ.hom y hy).2.1 p).1).2]; exact mulVec_zero _,
    fun h a m => ?_⟩
  have := K.op.2.2.2.1 (h.trans (mulVec_zero _).symm)
  rw [μ.ch]
  simpa only [mul_comm] using w820043.w151132 hy fun p => ⟨w320728 hy m (K.Bᵀ p), (congrArg (w820043 μ y _) (congrFun this p)).mp (w410652 hy x p)⟩
theorem w095264 (sp : w864606) (hy : y ∈ D.X) (h : ∀ z, D.w046811 y *ᵥ z = -I • z → D.pm y *ᵥ D.e2 z *ᵥ x = 0) : w176945 D x :=
  sp D x (.inl fun y' m => (w036984 (D := w964983.P.w744003 hy) ch w109143 ((w964983.P.w088943 hy).ge m)).1 (h _ (by
    change D.w046811 y *ᵥ -D.co y y' = -I • -D.co y y'
    rw [← (((ch D).1 _ hy).2 y' m).1, mulVec_neg, smul_neg]; exact congrArg _ (w736555 (w959996 hy) _))))

theorem w324956 (sp : w864606) : w078078 := fun D K μ n c => by
  have w794211 : ∀ x y, D.w046811 y *ᵥ x = 0 → D.pm y *ᵥ x = 0 := fun x y h => by simp [w243478, h]
  have z : ∀ x, w176945 D x → ∀ (w : List (Fin n)) a, w.foldr (c.δ · ·) (μ.ξ x a) = 0 := fun x h w a => by
    rw [μ.ch, sum_eq_zero fun p _ => mul_eq_zero_of_left (((μ.hom _ w964983.P.w350410).2.2.2 _ (w410652 w964983.P.w350410 x p).1).2.2.2.2.1
      (eventually_mem_nhdsWithin.mono fun y hy => ((w684590 ch w109143 hy).2 (w794211 x y (h y hy)) _ ((μ.hom y hy).2.1 p).1).2)) _]
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih, map_zero]
  refine ⟨fun x h w b => (w737934 c w b x).trans (z x h w _), fun y r => ?_⟩
  have hy := r.1
  have t := fun x b => w320728 hy (r.2 b).1 x
  have d := fun i => (r.2 i).2
  have ex : ∀ x, (∀ b, w820043 μ y (μ.ξ x (c.t b)) 0) → D.pm y *ᵥ x = 0 := fun x h => (w684590 ch w109143 hy).1 fun a m => by
    rw [c.ch]; simpa only [mul_comm] using w820043.w151132 hy fun b => ⟨d b a m, h b⟩
  have w059037 : ∀ x z b, μ.ξ (ad D.L ℂ z *ᵥ x) (c.t b) = ∑ i, c.δ i (μ.ξ z (c.t b)) * μ.ξ x (c.t i) +
      -∑ i, μ.ξ z (c.t i) * c.δ i (μ.ξ x (c.t b)) := fun x z b => by
    simp only [mul_comm (c.δ _ _), ← c.ch]
    linear_combination μ.w059037 z x (c.t b)
  have s0 : ∀ x, c.w933120 y 1 x → D.pm y *ᵥ x = 0 ∧ ∀ z, D.pm y *ᵥ ad D.L ℂ z *ᵥ x = 0 := fun x h =>
    have h := (w515963 r).1 h
    ⟨ex x fun b => h [] b zero_le_one, fun z => ex _ fun b => by
      simpa only [w059037, neg_zero, add_zero, List.foldr] using (w820043.w151132 hy fun i => ⟨d i _ (t z b), h [] i zero_le_one⟩).add hy
        ((w820043.w151132 hy fun i => ⟨t z i, h [i] b le_rfl⟩).v480196 hy)⟩
  have w456038 : ∀ x, (∀ b, w820043 μ y (μ.ξ x (c.t b)) 0 ∧ ∀ i, w820043 μ y (c.δ i (μ.ξ x (c.t b))) 0) → c.w933120 y 1 x := fun x h =>
    (w515963 r).2 fun w b l => match w, l with
      | [], _ => (h b).1
      | [i], _ => (h b).2 i
  have one : ∀ x (s : ℂ), D.pm y *ᵥ x = 0 → (∀ z, D.pm y *ᵥ (ad D.L ℂ z *ᵥ x + s • z) = 0) → ∀ i b,
      w820043 μ y (c.δ i (μ.ξ x (c.t b)) + -(s • c.δ i (c.t b))) 0 := fun x s h h' i b => by
    rw [c.sp i (μ.ξ _ _), c.sp i (c.t b), smul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    simp only [← mul_smul_comm, ← mul_neg, ← mul_add]
    refine w820043.w151132 hy fun p => ⟨d i _ ((μ.hom y hy).2.1 p).1, ?_⟩
    have := ((w684590 ch w109143 hy).2 h _ (t (K.Bᵀ p) b)).add hy (((w684590 ch w109143 hy).2 (h' (K.Bᵀ p)) _ (r.2 b).1).v480196 hy)
    rw [neg_zero, add_zero, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply] at this
    exact (congrArg (w820043 μ y · 0) (by linear_combination μ.w059037 (K.Bᵀ p) x (c.t b))).mpr this
  have w246440 := w778835 (w959996 hy)
  have mp : ∀ x, D.pm y *ᵥ D.v132842 y *ᵥ x = 0 := fun x => by
    rw [w243478, w366738 (w959996 hy), sub_eq_zero.2 (by rw [mulVec_smul, w366738 (w959996 hy)]), smul_zero]
  have w684688 : ∀ x z, D.pm y *ᵥ ad D.L ℂ z *ᵥ D.v132842 y *ᵥ x = 0 := fun x z => eq_zero_of_mulVec_eq_zero (w084195 D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change v783488.w505966.v027078 D _ _ = 0
      rw [v783488.w505966.w201046, w605519, map_neg, v783488.w505966.w494863, mulVec_mulVec, w964983.P.w085426 hy (w366738 (w959996 hy) x), zero_mulVec]
      simp)))
  refine ⟨fun x => ⟨⟨fun h => ex x fun b => (w515963 r).1 h [] b le_rfl, fun h => (w515963 r).2 fun w b l =>
    List.length_eq_zero_iff.1 (Nat.le_zero.1 l) ▸ (w684590 ch w109143 hy).2 h _ (r.2 b).1⟩, ⟨fun h => w095264 ch w109143 sp hy fun u e => ?_,
      fun h w b l => ?_⟩, fun h => w095264 ch w109143 sp hy fun u _ => ?_, fun h => (w515963 r).2 fun w b _ =>
        (z x h w _).symm ▸ w820043.v665726 hy⟩, fun i b => ?_⟩
  · obtain ⟨h0, h1⟩ := s0 x h
    have a0 : D.w046811 y *ᵥ (x - D.v132842 y *ᵥ x) = 0 := by
      rw [w243478, smul_eq_zero_iff_right (by simp), sub_eq_zero] at h0
      rw [mulVec_sub, w366738 (w959996 hy), w843047, ← h0, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, smul_neg, smul_smul, I_mul_I]
      simp
    have a1 : ad D.L ℂ u *ᵥ (x - D.v132842 y *ᵥ x) = 0 := by
      rw [← w669798 ((shift e _).trans (by rw [show ad D.L ℂ (v337716 y) *ᵥ _ = 0 from a0, mulVec_zero, zero_add])), mulVec_sub,
        mulVec_sub, h1, w684688, sub_zero]
    simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, w794211 _ _ a0]
  · rw [← sub_add_cancel x (D.v132842 y *ᵥ x), dotProduct_add, ← (w409315 r w b _).2, z _ h, (w820043.v665726 hy).2, zero_add]
    exact w456038 _ (fun b => ⟨(w684590 ch w109143 hy).2 (mp x) _ (r.2 b).1, fun i => by
      simpa using one _ 0 (mp x) (fun z => by rw [zero_smul, add_zero, w684688]) i b⟩) w b l
  · obtain ⟨h0, h1⟩ := s0 x fun w b l => h w b (l.trans one_le_two)
    have h := (w515963 r).1 h
    have h2 := (s0 _ (w456038 (ad D.L ℂ u *ᵥ x) fun b => ⟨(w684590 ch w109143 hy).2 (h1 u) _ (r.2 b).1, fun j => by
      simp only [w059037, map_add, map_neg, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib,
        fun i => mul_comm (μ.ξ x (c.t i)), fun i => mul_comm (c.δ i (μ.ξ x (c.t b)))]
      simpa only [neg_zero, add_zero, List.foldr] using ((w820043.w151132 hy fun i => ⟨d i _ (t u b), h [j] i one_le_two⟩).add hy
          (w820043.w151132 hy fun i => ⟨d j _ (d i _ (t u b)), h [] i zero_le_two⟩)).add hy (((w820043.w151132 hy fun i =>
            ⟨t u i, h [j, i] b le_rfl⟩).add hy (w820043.w151132 hy fun i => ⟨d j _ (t u i), h [i] b one_le_two⟩)).v480196 hy)⟩)).2 u
    simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, h0, h1, h2, smul_zero,
      add_zero]
  · have := (one (v337716 y) (-I) (w794211 _ _ (funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (w605519 (v337716 y) (v337716 y)) k))) (fun z => by
      rw [w605519, w243478]
      simp only [w063846.w046811, mulVec_add, mulVec_neg, mulVec_smul, w246440]
      match_scalars <;> ring_nf <;> simp) i b).add hy (w820043.smul hy (-I) (a := c.δ i (c.t b)) (z := if i = b then 1 else 0) (by
        rw [c.dt]; split_ifs; exacts [w820043.v122109 hy, w820043.v665726 hy]))
    rw [neg_add_cancel_right] at this
    exact (w409315 r [i] b _).2.symm.trans (this.2.trans (by split_ifs <;> simp))

end w581521.w704916.P
