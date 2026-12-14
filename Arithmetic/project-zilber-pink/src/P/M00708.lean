import P.M20610

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w105255
open w581521 Matrix Complex w581521.L w581521.w926680.A w581521.w569026.w544176 Function
open W (v699051 w748115 v426578 w039537)
open w926680 (w277309 w380327 w816164 w738794)
open w964983 (v930430 w731612)
open w964983.P (w350410 w893910)
variable {D : w063846} {m : ℕ} {E : Fin m → w063846} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {x : ∀ j, w295602 (E j).n ℝ} {y : w295602 D.n ℝ} {γ : w473129 D.n} {g : ∀ j, w473129 (E j).n} {N d : ℕ}
variable (ι) in
def w284578 (x : ∀ j, w295602 (E j).n ℝ) : w295602 D.n ℝ := ∑ j, w343542 (ι j) *ᵥ x j
variable (D E π ι) in
structure v821721 : Prop where
  s : ∀ j, v699051 (E j)
  h : ∀ j, D.Hom (E j) (π j)
  o : ∀ j, π j * ι j = 1
  z : ∀ i j, i ≠ j → π i * ι j = 0
  p : ∀ y ∈ D.X, ∑ j, w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y = y
  b : ∀ j, (E j).y₀ = w343542 (π j) *ᵥ D.y₀
namespace v821721
variable (c : v821721 D E π ι)
include c
theorem o' (j) : w343542 (π j) * w343542 (ι j) = 1 := by rw [← w932100, c.o, w261683]
theorem z' (i j) (e : i ≠ j) : w343542 (π i) * w343542 (ι j) = 0 := by rw [← w932100, c.z i j e]; exact Matrix.map_zero _ Rat.cast_zero
theorem w462872 (i) : w343542 (π i) *ᵥ w284578 ι x = x i := w571868 (π := fun j => w343542 (π j)) (ι := fun j => w343542 (ι j)) c.o' c.z' x i
theorem w837989 (hy : y ∈ D.X) (φ : ℝ →ₗ[ℚ] ℚ) : ∑ j, ι j *ᵥ π j *ᵥ (φ ∘ y) = φ ∘ y := by
  simp only [← w717446]
  exact (map_sum (φ.compLeft (Fin D.n)) _ _).symm.trans (congrArg (φ ∘ ·) (c.p y hy))
theorem w475049 (j x) : ad D.L ℚ x * ι j = ι j * ad (E j).L ℚ (π j *ᵥ x) := by
  obtain ⟨G, g1, g2, w731638⟩ : ∃ G : w508236 D.n, D.y₀ ∈ w398963 G ∧ (∀ x, ∀ v ∈ G, ad D.L ℚ x *ᵥ v ∈ G) ∧ ∀ v ∈ G, ∑ j, ι j *ᵥ π j *ᵥ v = v := by
    have a : w240050.w620167.v424036 D ≤ w398963 (sInf {U | ∀ y ∈ D.X, y ∈ w398963 U}) := Submodule.span_le.2 fun y m => w791294.2 fun _ k => k y m
    have b : ∀ V, (∀ y ∈ D.X, y ∈ w398963 V) → sInf {U | ∀ y ∈ D.X, y ∈ w398963 U} ≤ V := fun _ k => sInf_le k
    exact ⟨_, a (Submodule.subset_span w350410), fun x _ w => Submodule.mem_comap.1 (b (Submodule.comap (ad D.L ℚ x).mulVecLin _) (fun y m =>
      w034229.2 (by rw [← w691207]; exact a (w240050.w620167.v714870 _ (Submodule.subset_span m)))) w), fun v m =>
      (LinearMap.sum_apply _ (fun j => (ι j).mulVecLin ∘ₗ (π j).mulVecLin) v).symm.trans (b (LinearMap.eqLocus _ .id)
        (fun y t => w990276.2 fun φ => (LinearMap.sum_apply _ _ _).trans (c.w837989 t φ)) m)⟩
  have w456038 : ∀ x, ∀ v ∈ G, (∀ i, i ≠ j → ad (E i).L ℚ (π i *ᵥ x) *ᵥ π i *ᵥ v = 0) →
      ad D.L ℚ x *ᵥ v = ι j *ᵥ ad (E j).L ℚ (π j *ᵥ x) *ᵥ π j *ᵥ v := fun x v m t => by
    rw [← w731638 _ (g2 x v m), Finset.sum_eq_single j (fun i _ e => by rw [← w555077 ((c.h i).1 x).symm, t i e, mulVec_zero]) (by simp),
      w555077 ((c.h j).1 x).symm]
  have w354858 : ∀ v, π j *ᵥ ι j *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o, one_mulVec]
  have w174531 : ∀ i, i ≠ j → ∀ v, π i *ᵥ ι j *ᵥ v = 0 := fun i e v => by rw [mulVec_mulVec, c.z i j e, zero_mulVec]
  have t : G.map (π j).mulVecLin = ⊤ := ((c.s j).2 _ (by
    rintro u _ ⟨v, m, rfl⟩
    exact ⟨_, g2 (ι j *ᵥ u) v m, (w555077 ((c.h j).1 _).symm v).symm.trans (by rw [w354858]; rfl)⟩)).resolve_left fun e => (c.s j).1 (by
      have : (E j).y₀ ∈ w398963 (G.map (π j).mulVecLin) := by rw [w211200, c.b j]; exact ⟨_, g1, rfl⟩
      rw [e] at this
      exact (w934931 (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this)
  have w059037 : ∀ u w, ι j *ᵥ ad (E j).L ℚ u *ᵥ w ∈ G := fun u w => by
    obtain ⟨v, m, rfl⟩ := t.ge (Submodule.mem_top (x := w))
    have := g2 (ι j *ᵥ u) v m
    rwa [w456038 _ v m fun i e => by rw [w174531 i e, w611040, zero_mulVec], w354858] at this
  have w504903 : ∀ v, ι j *ᵥ v ∈ G := fun v => ((c.s j).2 (G.comap (ι j).mulVecLin) fun u w _ => w059037 u w).elim (fun e => by
    rw [w128633 (E j).mem (x := v) (mulVec_injective (funext fun w => ((Submodule.mem_bot ℚ).1 (e.le (w059037 v w))).trans
      (zero_mulVec w).symm)), mulVec_zero]
    exact zero_mem _) fun e => e.ge trivial
  exact mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, w456038 x _ (w504903 v) fun i e => by rw [w174531 i e, mulVec_zero], w354858])
theorem w119288 (j x) : ad D.L ℝ x * w343542 (ι j) = w343542 (ι j) * ad (E j).L ℝ (w343542 (π j) *ᵥ x) :=
  (w934931 (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (w343542 (ι j)) ∘ₗ w447472 D.L ℝ)
    (mulLinearMap ℝ (w343542 (ι j)) ∘ₗ w447472 (E j).L ℝ ∘ₗ (w343542 (π j)).mulVecLin))).2 (fun x _ =>
      show ad D.L ℝ _ * w343542 (ι j) = w343542 (ι j) * ad (E j).L ℝ (w343542 (π j) *ᵥ _) by rw [w506176, w691207, w691207, ← w932100, ← w932100, c.w475049]) w889875
theorem e721402 (hy : y ∈ D.X) (j) : w842049 (E j) D (w343542 (ι j)) (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y) 1 := by
  have w354858 : ∀ v, w343542 (π j) *ᵥ w343542 (ι j) *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o', one_mulVec]
  have a : ∀ x, ad D.L ℝ (w343542 (ι j) *ᵥ x) * w343542 (ι j) = w343542 (ι j) * ad (E j).L ℝ x := fun x => by rw [c.w119288, w354858]
  have b : ad D.L ℝ (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y) * w343542 (ι j) = 0 := by rw [c.w119288, mulVec_sub, w354858, sub_self, w611040, Matrix.mul_zero]
  refine ⟨a, b, fun x hx => ?_, LeftInverse.injective (g := (w343542 (π j)).mulVec) w354858, w307637 fun u v => by
    rw [one_smul, w891079, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w303567 (c.w119288 j) u,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, a, Matrix.mul_assoc, ← Matrix.mul_assoc (w343542 (π j)), c.o', Matrix.one_mul]⟩
  obtain ⟨v, -, rfl, -⟩ := ((v424036 (E j)).2.2.2.2 _ (v080706 (c.h j) hy)).2.2.1 x hx
  have e1 : NormedSpace.exp (ad D.L ℝ (w343542 (ι j) *ᵥ v)) * w343542 (ι j) = w343542 (ι j) * NormedSpace.exp (ad (E j).L ℝ v) :=
    v136111 (w109292 (w343542 (ι j))) (A := ad D.L ℝ (w343542 (ι j) *ᵥ v)) (B := ad (E j).L ℝ v) (a v)
  have e0 : ad D.L ℝ (w343542 (ι j) *ᵥ v) *ᵥ (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y) = 0 := by
    rw [w605519, mulVec_mulVec v, b, zero_mulVec, neg_zero]
  have e2 : _ * _ = _ * _ := v136111 (w109292 (replicateCol (Fin 1) (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y))) (A := ad D.L ℝ (w343542 (ι j) *ᵥ v))
    (B := 0) (show _ * _ = _ * _ from Matrix.ext fun i _ => (congrFun e0 i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at e2
  replace e2 : NormedSpace.exp (ad D.L ℝ (w343542 (ι j) *ᵥ v)) *ᵥ (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y) = y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y :=
    funext fun i => congrFun (congrFun e2 i) 0
  rw [← w555077 e1, ← e2, ← mulVec_add, add_sub_cancel]
  exact (w239370 (w535715 _)).2 y hy
theorem w250075 (j t) : w284578 ι (update x j t) = w343542 (ι j) *ᵥ t + (w284578 ι x - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ w284578 ι x) := by
  rw [c.w462872, w284578, w284578, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self,
    add_sub_cancel_left]
  exact congrArg _ (Finset.sum_congr rfl fun i m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem w717005 (h : ∀ j, x j ∈ (E j).X) : w284578 ι x ∈ D.X := v777704 (P := fun u => w284578 ι u ∈ D.X) (x₀ := fun j => w343542 (π j) *ᵥ D.y₀)
  ((congrArg (· ∈ D.X) (c.p _ w350410)).mpr w350410) fun y j m => (congrArg (· ∈ D.X) (c.w250075 j _)).mpr ((c.e721402 m j).mem _ (h j))
theorem w353548 (a : w323984 D.L D.y₀ γ) (r : ∀ j, w277309 (g j) * π j = π j * w277309 γ) (hy : y ∈ D.X) :
    v089970 γ y = w284578 ι fun j => v089970 (g j) (w343542 (π j) *ᵥ y) :=
  (c.p _ (w893910 a hy)).symm.trans (Finset.sum_congr rfl fun j _ => congrArg _ (w663712 (r j) y).symm)
theorem w793954 (r : ∀ j, w277309 (g j) * π j = π j * w277309 γ) (hy : y ∈ D.X) :
    D.w825404 (v930430 D γ) y = ∏ j, (E j).w825404 (v930430 (E j) (g j)) (w343542 (π j) *ᵥ y) := by
  have pl : ∀ j, (E j).v132842 (E j).y₀ * (w343542 (π j)).map ofReal = (w343542 (π j)).map ofReal * D.v132842 D.y₀ := fun j => by
    rw [c.b j]; exact w618899 (c.h j) _
  have t : D.v132842 D.y₀ = D.w046811 D.y₀ * -((2 : ℂ)⁻¹ • (I • 1 + D.w046811 D.y₀)) := by
    rw [w063846.v132842, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, mul_one, sq]
  generalize -((2 : ℂ)⁻¹ • (I • 1 + D.w046811 D.y₀)) = T at t
  refine w069380 (π := fun j => (w343542 (π j)).map ofReal) (ι := fun j => (w343542 (ι j)).map ofReal) (Y := D.w046811 D.y₀)
    (T := T * (v930430 D γ * D.e2 (D.co D.y₀ y) * D.v132842 D.y₀) - T)
    (fun j => (w709852 _ _).symm.trans (by rw [c.o']; exact Matrix.map_one _ ofReal_zero ofReal_one))
    (fun i j e => (w709852 _ _).symm.trans (by rw [c.z' i j e]; exact Matrix.map_zero _ ofReal_zero))
    (fun j => w190283 (w206999 (w206999 (w206999 (pl j) (w584693 (r j))) (by rw [c.b j, w734129 (c.h j) w350410 hy]; exact w441559 (c.h j) _)) (pl j))
      (w665977 w883966 (pl j))) (by rw [mul_sub, ← mul_assoc (D.w046811 _), ← t]; noncomm_ring) ?_
  simp only [w063846.w046811, w108612, ← w709852]
  refine (map_sum ofRealHom.mapMatrix _ _).symm.trans (congrArg (Matrix.map · ofReal) ?_)
  exact (Finset.sum_congr rfl fun j _ => by rw [w303567 (c.w119288 j), v451631 (c.h j)]).trans ((w963047 _ _).symm.trans (congrArg _ (c.p _ w350410)))
theorem w113901 : ∑ j, v426578 (E j) ≤ v426578 D := (Nat.le_div_iff_mul_le two_pos).2 (by
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _).trans (w925716 (π := fun j => w343542 (π j)) (ι := fun j => w343542 (ι j))
    c.o' c.z' fun j => (c.w119288 j _).trans (by rw [← c.b j])))
theorem w206267 : m ≤ D.n := by
  simpa using (Finset.card_nsmul_le_sum _ _ 1 fun j _ => (w569026.w725121.w568974 (c.s j)).elim fun _ e => by omega).trans
    (c.w113901.trans w569026.w725121.w221502)
theorem w112039 (h : ∀ j, (E j).w296332 (x j)) : D.w296332 (w284578 ι x) := (w183834 (c.w717005 fun j => (h j).1)).2 fun φ ψ => by
  rw [← c.w837989 (c.w717005 fun j => (h j).1) ψ, mulVec_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [w555077 (c.w475049 j _), ← w717446, ← w717446, c.w462872, (w183834 (h j).1).1 (h j), mulVec_zero]
variable (hd : ∀ j a b, (d : ℚ) * π j a b ∈ (⊥ : Subring ℚ)) (hd' : ∀ j a b, (d : ℚ) * ι j a b ∈ (⊥ : Subring ℚ))
include hd hd'
theorem w807418 (t : 3 ∣ N) (h : γ ∈ D.w499190 (N * (d * d))) (j) : ∃ g ∈ (E j).w499190 N, w277309 g * π j = π j * w277309 γ :=
  (w659146 (c.o j) (fun x => by rw [c.w475049, mulVec_mulVec, c.o, one_mulVec]) (hd j) (hd' j) (fun γ A a _ e x hx => by
    have := v080706 (c.h j) (w893910 a (c.w717005 (w215508 (X := fun i => (E i).X) (fun i => w350410) hx)))
    rwa [show w343542 (π j) *ᵥ v089970 γ _ = _ from (w555077 (show w343542 A * w343542 (π j) = w343542 (π j) * w656176 ℝ γ by
      rw [← w555943, ← w932100, ← w932100, e]) _).symm, c.w462872, update_self] at this) h
    (w569026.w249253.w489657 (t.mul_right _) h _ fun z => by
      rw [Matrix.mul_assoc, (c.h j).1, ← Matrix.mul_assoc, ← c.w475049, Matrix.mul_assoc]).symm).imp fun _ u => ⟨u.1, u.2.2⟩
theorem up (h : ∀ j, g j ∈ (E j).w499190 (N * (d * d))) : ∃ γ ∈ D.w499190 N, ∀ j, w277309 (g j) * π j = π j * w277309 γ := by
  have k : ∀ g : ∀ j, w473129 (E j).n, (∀ j, g j ∈ (E j).w499190 (N * (d * d))) → ∃ A, (∀ j, w277309 (g j) * π j = π j * A) ∧
      (1 - ∑ j, ι j * π j) * A = 1 - ∑ j, ι j * π j ∧ D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g h => by
    have l : ∀ i, w277309 (g i) * π i = π i * (1 + ∑ j, ι j * ((w277309 (g j) - 1) * π j)) := fun i => by
      rw [Matrix.mul_add, w383890 c.o c.z, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    refine ⟨_, l, (w105579 c.o c.z _ _).trans (mul_one _), ⟨fun x => w861673 (π := π) (ι := ι) (fun i => ?_) ?_, fun y hy => ?_⟩, fun a b => ?_⟩
    · rw [← w206999 (l i) ((c.h i).1 x).symm, ← w206999 ((c.h i).1 _).symm (l i), ← w555077 (l i)]
      exact congrArg (· * π i) (w787498 (la (h i)) _)
    · rw [← mul_assoc, w105579 c.o c.z, mul_one, mul_add (ad D.L ℚ _), Finset.mul_sum]
      simp only [← Matrix.mul_assoc (ad D.L ℚ _), c.w475049, Matrix.mul_assoc (ι _)]
      rw [w105579 c.o c.z, mul_one, add_mulVec, one_mulVec, sum_mulVec, w512220, w963047]
      simp only [← mulVec_mulVec, fun j => w303567 (c.w475049 j)]
      rw [w105579 c.o c.z]
    · have e : ∀ j, (Rat.castHom ℝ).mapMatrix (ι j * ((w277309 (g j) - 1) * π j)) = w343542 (ι j) * ((w656176 ℝ (g j) - 1) * w343542 (π j)) := fun j =>
        (w932100 _ _).trans (by
          rw [w932100, show w343542 (w277309 (g j) - 1) = _ from (map_sub (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg₂ _ (w555943 _) w261683)])
      change (Rat.castHom ℝ).mapMatrix _ *ᵥ y ∈ _
      simp only [map_add, map_one, map_sum, e, add_mulVec, one_mulVec, sum_mulVec, ← mulVec_mulVec, sub_mulVec, mulVec_sub,
        Finset.sum_sub_distrib, c.p y hy, add_sub_cancel]
      exact c.w717005 fun j => w893910 (la (h j)) (v080706 (c.h j) hy)
    choose t e using fun j => w347113 (hd' j) (hd j) (w751940 (h j)) a b
    exact ⟨∑ j, t j, by simp only [add_sub_cancel_left, Matrix.sum_apply, e, Int.cast_sum, Finset.mul_sum]⟩
  obtain ⟨A, p1, p2, w042049, w182631⟩ := k g h
  obtain ⟨A', r1, r2, w080042, w773159⟩ := k (fun j => (g j)⁻¹) fun j => inv_mem (h j)
  obtain ⟨γ, u, rfl⟩ := w421457 (w861673 (π := π) (ι := ι) (fun i => by rw [← w206999 (p1 i) (r1 i), (w011396 _).1, w883966])
    (by rw [← mul_assoc, p2, r2, mul_one])) w042049 w080042 w182631 w773159
  exact ⟨γ, u, p1⟩
theorem w183923 (d0 : 0 < d) {Γ B} (l : w816164 D Γ B) (j) : ∃ Γ', w816164 (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ a ∈ Γ', ∃ γ ∈ Γ, ∀ i, w277309 (update (fun i => (1 : w473129 (E i).n)) j a i) * π i = π i * w277309 γ := by
  obtain ⟨φ, e⟩ : ∃ φ : ∀ i, w473129 (E j).n × w473129 D.n →* w473129 D.n × w473129 (E i).n, ∀ i p,
      φ i p = (p.2, update (fun i => (1 : w473129 (E i).n)) j p.1 i) := ⟨fun i => (MonoidHom.snd _ _).prod ((Pi.evalMonoidHom _ i).comp
        ((MonoidHom.mulSingle (fun i => w473129 (E i).n) j).comp (MonoidHom.fst _ _))), fun _ _ => rfl⟩
  obtain ⟨S, s⟩ : ∃ S : Subgroup (w473129 (E j).n × w473129 D.n), ∀ a γ, (a, γ) ∈ S ↔
      ∀ i, w277309 (update (fun i => (1 : w473129 (E i).n)) j a i) * π i = π i * w277309 γ :=
    ⟨⨅ i, (w534253 (π i)).comap (φ i), fun a γ => by simp only [Subgroup.mem_iInf, Subgroup.mem_comap, e]; exact Iff.rfl⟩
  have t : ∀ a ∈ (E j).w499190 (3 * (d * d)), ∃ γ ∈ D.w499190 3, (a, γ) ∈ S := fun a m => by
    simp only [s]
    exact c.up hd hd' ((forall_update_iff (fun i => (1 : w473129 (E i).n)) fun i (a : w473129 (E i).n) => a ∈ (E i).w499190 (3 * (d * d))).2
      ⟨m, fun i _ => one_mem _⟩)
  have u := v498322 t l.2.1.ne'
  exact ⟨_, w805267 (fun _ m => (w081282.1 m).1) ⟨u.1, u.2.trans l.2.2⟩ (mul_pos three_pos (mul_pos d0 d0)) (dvd_mul_right _ _),
    fun a m => by simpa only [s] using (w081282.1 m).2⟩
omit hd hd' in
theorem w026549 (cn : w731612) (hx : ∀ i, x i ∈ (E i).X) {j a t} (ht : t ∈ (E j).X) (u : w323984 D.L D.y₀ γ)
    (r : ∀ i, w277309 (update (fun i => (1 : w473129 (E i).n)) j a i) * π i = π i * w277309 γ) :
    w284578 ι (update x j (v089970 a t)) = v089970 γ (w284578 ι (update x j t)) ∧
      (E j).w825404 (v930430 (E j) a) t = D.w825404 (v930430 D γ) (w284578 ι (update x j t)) := by
  have v := c.w717005 (w215508 (X := fun i => (E i).X) hx ht)
  rw [c.w353548 u r v, c.w793954 r v, Finset.prod_eq_single j (fun i _ e => by
    rw [update_of_ne e, show v930430 (E i) 1 = 1 from w533388]; exact w964983.P.w827375 cn (v080706 (c.h i) v)) (by simp)]
  simp only [c.w462872, update_self, and_true]
  refine congrArg _ (funext fun i => ?_)
  by_cases e : i = j
  · subst e; simp only [update_self]
  · simp only [update_of_ne e, w964983.P.v834731]
theorem v276258 (cn : w731612) (w595371 : w738794) (d0 : 0 < d) {Γ B} (l : w816164 D Γ B) (j) : ∃ Γ', w816164 (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ k, ∀ f ∈ w164613 D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) → (fun t => f (w284578 ι (update x j t))) ∈ w164613 (E j) Γ' k := by
  obtain ⟨Γ', p, q⟩ := c.w183923 hd hd' d0 l j
  refine ⟨Γ', p, fun k f F x hx => And.intro (w964983.P.w887782 ((c.e721402 (c.w717005 hx) j).w414667 w595371 F.1) fun t _ => congrArg f (c.w250075 j t))
    fun a m t ht => ?_⟩
  obtain ⟨γ, m, r⟩ := q a m
  obtain ⟨u, v⟩ := c.w026549 cn hx ht (la (l.1 m)) r
  beta_reduce
  rw [u, v]
  exact F.2 γ m _ (c.w717005 (w215508 (X := fun i => (E i).X) hx ht))
end v821721
end w399838.w561525.w105255
