import P.M19994
import P.M95768
import P.M48485
import P.M95820

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w892023
open Matrix Complex w581521.L w581521.w418758 W Ab Filter Topology PadicInt
open w245920.M hiding w600122 w101144
open w810138 (v460876 v886128 w040329)
open w245920 (w509195 w704268 v729306)
open E (w870640)
open w234091.w236753 (v153280 w230028)

variable {n g l : ℕ} [hl : Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev v593690 (G X : Matrix ι ι ℚ_[l]) : Prop := Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (G ^ l ^ k - 1)) atTop (𝓝 X)
theorem w702372 (k : ℕ) : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
theorem w575353 : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem w266054 {f : ℕ → Matrix ι ι ℚ_[l]} {X} (h : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (f k - 1)) atTop (𝓝 X)) :
    Tendsto f atTop (𝓝 1) := by
  simpa only [smul_inv_smul₀ (w702372 _), sub_add_cancel, zero_smul, zero_add] using
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l])) Padic.norm_p_lt_one).smul h).add_const 1
theorem w277042 {G X : w427199 n ℚ_[l]} {b Λ : Matrix ι ι ℚ_[l]} (p : v593690 G X) (q : v593690 b Λ) (r : w295602 n ℚ_[l] →ₗ[ℚ_[l]] Matrix ι ι ℚ_[l])
    {W : w943200 n ℚ_[l]} (k : ∀ x ∈ W, G *ᵥ x ∈ W ∧ b * r x = r (G *ᵥ x) * b) : ∀ x ∈ W, Λ * r x - r x * Λ = r (X *ᵥ x) := fun x m => by
  have e : ∀ j, G ^ j *ᵥ x ∈ W ∧ b ^ j * r x = r (G ^ j *ᵥ x) * b ^ j := fun j => by
    induction j with
    | zero => simpa using m
    | succ j h =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec]
      exact ⟨(k _ h.1).1, by rw [mul_assoc, h.2, ← mul_assoc, (k _ h.1).2, mul_assoc]⟩
  refine (tendsto_nhds_unique ((q.mul_const _).sub (q.const_mul _)) (((((r ∘ₗ (mulVecBilin ℚ_[l] ℚ_[l]).flip x
    ).continuous_of_finiteDimensional.tendsto X).comp p).mul (w266054 q)).congr fun j => ?_)).trans (mul_one _)
  change r (_ *ᵥ x) * _ = _
  rw [smul_mulVec, sub_mulVec, one_mulVec, map_smul, map_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul,
    ← (e _).2]
  congr 1; noncomm_ring

variable {D : w063846} {C : D.v410370} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w810138.w300491 g} {σ : w509195} {a : w427199 D.n ℤ_[l]}
  {b : v460876 g ℤ_[l]} {k : w870640} (P : v921748 l)
theorem w534697 {G : w427199 D.n ℚ_[l]} {b Λ : v460876 g ℚ_[l]} {x} (p : v593690 G (ad D.L _ x)) (q : v593690 b Λ) (k : ∀ z ∈ v015092 U, G.map P.j *ᵥ z ∈ v015092 U ∧
    b.map P.j * w541791 ρ ℂ z = w541791 ρ ℂ (G.map P.j *ᵥ z) * b.map P.j) :
    ∀ z ∈ v015092 U, Λ.map P.j * w541791 ρ ℂ z - w541791 ρ ℂ z * Λ.map P.j = w541791 ρ ℂ (ad D.L ℂ (P.j ∘ x) *ᵥ z) :=
  w682707 P.j fun z m => w277042 p q (w541791 ρ _) (W := v024928 P.j (v015092 U)) (fun z m => ⟨w951401 (w101144 _ _ _) (k _ m).1,
    Matrix.map_injective P.j.injective (by
      simp only [Matrix.map_mul, w504422, w101144]; exact (k _ m).2)⟩) _ (w951401 (w993863 _ z) (w382815 m))
theorem w370650 {u : ℕ → w427199 D.n ℤ} (r : ∀ j, w293067 j a = w744206 _ (u (l ^ j))) : w977758 u (v729306 a) :=
  fun j => (w198752 (b := v116123 _)).2 ((r j).trans (w228847 _).symm)
theorem w087246 : v729306 (1 : w427199 n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
theorem w177749 (w553964 : w938007) (m : w704268 C σ y y a) (s : σ ∈ w239167 k) (o : w293067 2 a = w293067 2 1) : ∃ x, v593690 (v729306 a) (ad D.L _ x) ∧
    v729306 a ∈ Algebra.adjoin ℚ_[l] {ad D.L _ x} ∧ P.j ∘ x ∈ v750528 C k y P := by
  obtain ⟨A, h⟩ := (w553964 l _ P.j).1 (v729306 a) (w087246 (n := D.n) (l := l) ▸ w198752.2 o)
  obtain ⟨h1, -, h2⟩ := (w553964 l _ P.j).2.1 _ _ h
  obtain ⟨x, rfl⟩ := w492796 D.mem fun x => (w277042 h2 h2 (w447472 D.L _) (W := ⊤)
    (fun x _ => ⟨trivial, w883293 Coe.ringHom (w101371 m).2 x⟩) x trivial).symm
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  exact ⟨x, h2, h1 ▸ Algebra.self_mem_adjoin_singleton _ _, Submodule.subset_span ⟨w, _, x, ⟨σ, s, m⟩, w370650 r, h, rfl⟩⟩
variable (l) in
theorem deep (fin : w851932.w383877) (i : C.w231743 k y) : ∃ E : w870640, FiniteDimensional ℚ E ∧ ∀ σ ∈ w239167 E, ∀ a : w427199 D.n ℤ_[l], w704268 C σ y y a →
    w293067 2 a = w293067 2 1 := (fin D C k y i _ v424999).2.imp fun _ h => ⟨h.1, fun σ s _ m => m.elim fun w q =>
      (w668018 m q.1 v424999 dvd_rfl (h.2 σ w s q.1)).trans ((map_one _).trans (map_one _).symm)⟩
theorem w439201 (w553964 : w938007) : w209888.v056009 l C k y ≤ v024928 P.j (Submodule.span ℂ
    {b | ∃ ω ∈ w581521.W.w137743 D, ∃ a ∈ v750528 C k y P, b = ω.map (Rat.castHom ℂ) *ᵥ a}) := Submodule.span_le.2 (by
  rintro _ ⟨ω, o, u, G, x, ⟨σ, s, m⟩, t, ⟨N, w314287, h⟩, rfl⟩
  refine Submodule.subset_span ⟨ω, o, _, ?_, (w101144 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast P.j _))⟩
  obtain ⟨a, r⟩ := w981634 (p := l) m
  obtain rfl : G = v729306 a := tendsto_nhds_unique t (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (w370650 r k i j)) w575353))
  have w857491 : ∀ M, w704268 C (σ ^ (M + 1)) y y (a ^ (M + 1)) := fun M => by
    induction M with
    | zero => rw [zero_add, pow_one, pow_one]; exact mk_iff.2 ⟨u, m, r⟩
    | succ M h => rw [pow_succ σ, pow_succ a]; exact v935861 (mk_iff.2 ⟨u, m, r⟩) h
  have w558785 : ∀ M, v729306 (a ^ M) = v729306 a ^ M := map_pow (Coe.ringHom (p := l)).mapMatrix a
  obtain ⟨j, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1
    (tendsto_pi_nhds.1 (w266054 h) i) i')).eventually_le_const (inv_pos.2 (pow_pos (Nat.cast_pos.2 hl.out.pos) 2))).exists
  obtain ⟨M, w717726⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos w314287 (v424999 (p := l) (j := j)))
  obtain ⟨z, w617143, -, w020316⟩ := w177749 P w553964 (w857491 M) (pow_mem (show σ ∈ w239167 k from s) _) (w198752.1 (by rwa [w558785, w087246, ← w717726]))
  obtain rfl : z = (l : ℚ_[l]) ^ j • x := w304938 D.mem ((tendsto_nhds_unique w617143 (((h.comp (tendsto_add_atTop_nat j)).const_smul
    ((l : ℚ_[l]) ^ j)).congr fun i => by
      rw [Function.comp, w558785, ← w717726, ← pow_mul, smul_smul, pow_add, pow_add, _root_.mul_inv_rev, mul_inv_cancel_left₀ (w702372 j),
        mul_comm (l ^ i), mul_assoc])).trans (w758509 _ _).symm)
  exact ((v024928 P.j _).smul_mem_iff (x := x) (w702372 j)).1 (w951401 rfl w020316))
open MvPolynomial in
theorem w846707 {S : w911996} (w553964 : w938007) (pl : w435401) (fin : w851932.w383877) (ht : w306800.w917669 S) (i : (S.C D).w231743 k y) :
    ∀ W ≤ v015092 (D.w107538 (D.v804134 y)), (∀ a ∈ v750528 (S.C D) k y P, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : w509195, ∃ s : List (w427199 D.n ℂ),
      (∀ A ∈ s, ∃ Z ∈ v015092 (D.v804134 y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((s.prod * v926915 D.L (v337716 y) * s.prod⁻¹) *ᵥ w) ∈ W := fun W le st t => by
  obtain ⟨E, w864189, dp⟩ := deep l fin i
  have := i.2.1
  obtain ⟨v, w573381⟩ := (pl l).2 P t.symm
  obtain ⟨s, Z, G, w617143, rfl, w020316⟩ := ht D y (k ⊔ E) ⟨i.1, inferInstance, le_sup_left (a := k) i.2.2.1,
    fun a b => le_sup_left (a := k) (i.2.2.2 a b)⟩ l v
  refine ⟨_, List.forall_mem_ofFn_iff.2 fun j => ⟨Z j, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => w318149.2) (w617143 j).1,
    (w617143 j).2, rfl⟩, fun w m => ?_⟩
  generalize (List.ofFn fun i => D.e2 (Z i)).prod = G at *
  obtain ⟨f, e⟩ := LinearMap.exists_extend (LinearMap.id (R := ℚ) (M := D.w107538 (D.v804134 y)))
  let A := LinearMap.toMatrix' ((D.w107538 (D.v804134 y)).subtype ∘ₗ f)
  have A1 : ∀ x, A *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  have A2 : A.map (Rat.castHom ℂ) *ᵥ w = w := w121806 (W := LinearMap.eqLocus (mulVecLin _) .id) (fun x p => by
    change A.map _ *ᵥ _ = v337716 _
    rw [w572096]
    exact (w101144 (Rat.castHom ℂ) A x).symm.trans (congrArg _ ((A1 x).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, p⟩)))))
      (w419095 t.symm w ▸ w125576 t.symm (le m))
  have k : ∀ z : ℂ, z ≠ 0 → (G * (1 + (z - 1) • D.v132842 y + (z⁻¹ - 1) • D.pm y) * G⁻¹) *ᵥ w ∈ v024928 (t : ℂ →+* ℂ) W := fun z z0 =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ p => by
      have ev : ∀ M : w427199 D.n ℂ, φ (M *ᵥ w) = ∑ q : Fin D.n × Fin D.n, φ (Pi.single q.1 1) * w q.2 * M q.1 q.2 := fun M => by
        rw [pi_eq_sum_univ' (M *ᵥ w), map_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have w521630 : ∀ M : w427199 D.n ℂ, eval (fun q => (M * A.map (Rat.castHom ℂ)) q.1 q.2)
          (∑ q : Fin D.n × Fin D.n, MvPolynomial.C (φ (Pi.single q.1 1) * w q.2) * X q) = φ (M *ᵥ w) := fun M => by
        simp only [map_sum, eval_mul, eval_C, eval_X]
        rw [← ev, ← mulVec_mulVec, A2]
      refine (w521630 _).symm.trans (w020316 A _ (fun x => A1 x ▸ (f x).2) (fun σ u s mu => ?_) z z0)
      obtain ⟨a, r⟩ := w981634 (p := l) mu
      have w845128 := mk_iff.2 ⟨u, mu, r⟩
      obtain ⟨x, -, x1, w838305⟩ := w177749 P w553964 w845128 (k := k) (fun c p => s c (le_sup_left (a := k) p)) (dp σ (fun c p => s c (le_sup_right (a := k) p)) a w845128)
      have o : φ (((v729306 a).map P.j).map t.symm *ᵥ w) = 0 := (Submodule.mem_dualAnnihilator φ).1 p _ (w951401
        ((w101144 _ _ _).trans (congrArg (· *ᵥ (t ∘ w)) (Matrix.ext fun _ _ => t.apply_symm_apply _))) (w006465 (s := {ad D.L ℂ (P.j ∘ x)})
          (fun _ e => e ▸ st _ w838305) (w437417 P.j (fun _ e => e ▸ Algebra.subset_adjoin (w600122 _ x)) x1) _ m))
      refine squeeze_zero (fun _ => v.ν.nonneg _) (fun j => ?_) (mul_zero (∑ q : Fin D.n × Fin D.n, v.ν (φ (Pi.single q.1 1) * w q.2)) ▸
        (w575353 (l := l)).const_mul _)
      rw [show (fun q : Fin D.n × Fin D.n => ((w692049.w277309 (u (l ^ j)) * A) q.1 q.2 : ℂ)) = fun q => ((u (l ^ j)).map (Int.cast : ℤ → ℂ) *
        A.map (Rat.castHom ℂ)) q.1 q.2 from funext fun q => by simp [mul_apply, w692049.w277309], w521630, ← v.ν.map_neg, ← zero_sub, ← o, ← map_sub,
        ← sub_mulVec, ev, Finset.sum_mul]
      refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun q _ => (map_mul v.ν _ _).trans_le (mul_le_mul_of_nonneg_left
        (.trans (le_of_eq ?_) (w370650 r j q.1 q.2)) (v.ν.nonneg _)))
      rw [← w573381, map_sub, map_sub, map_intCast, map_intCast]; rfl
  refine Set.mem_of_eq_of_mem (congrArg (t ∘ ·) ?_) ((v024928 (t : ℂ →+* ℂ) W).smul_mem (2 / 3) (sub_mem (k 2⁻¹ (by simp)) (k 2 (by simp))))
  rw [← sub_mulVec, ← smul_mulVec, ← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, w957593, w992889, w804872, w415392]
  congr 3
  module

omit hl in
theorem w443571 {c : v460876 g ℂ} (h : ∀ A : v460876 g ℚ, w810138.w238469 A → Commute ((Rat.castHom ℂ).mapMatrix A) c) : ∃ r : ℂ, c = r • 1 := by
  have k : ∀ S : v460876 g ℚ, Sᵀ = S → Commute ((Rat.castHom ℂ).mapMatrix S) c := fun S e => by
    have := ((h (S * J _ ℚ) (by rw [w810138.w238469, transpose_mul, e, J_transpose]; noncomm_ring)).mul_left (h _ w234091.w236753.w923781)).neg_left
    rwa [← map_mul, ← map_neg, mul_assoc, J_squared, mul_neg, neg_neg, mul_one] at this
  obtain ⟨r, e⟩ := mem_range_scalar_of_commute_single (M := c) fun i j d => by
    have := (k _ (transpose_single i i 1)).mul_left (k (single i j 1 + single j i 1) (by
      rw [transpose_add, transpose_single, transpose_single, add_comm]))
    rwa [← map_mul, mul_add, single_mul_single_same, single_mul_single_of_ne _ _ _ _ d, add_zero, mul_one, RingHom.mapMatrix_apply,
      map_single, map_one] at this
  exact ⟨r, by rw [← e, smul_one_eq_diagonal, scalar_apply]⟩
variable {π : w810138.w300491 g → w295602 D.n ℝ} (s : w234091.w568521 D ρ π)
include s
open w234091 w234091.v747052 in
theorem w826825 (hk : w678707) (w603763 : w234091.w418758) (sk : w334258) (z : σ (C.ζ 3) = C.ζ 3) {v} (m : w810138.w180751 σ τ τ v) (c : w810138.w217070 3 (v 3) 1)
    (hb : ∀ j, w510753 j b = w810138.w645496.w293067 _ (v (l ^ j))) : ∃ a : w427199 D.n ℤ_[l], w704268 C σ (π τ) (π τ) a ∧
      ∀ x, b.map (w399938 P) * w541791 ρ ℂ x = w541791 ρ ℂ (a.map (w399938 P) *ᵥ x) * b.map (w399938 P) := by
  obtain ⟨T, t1, t2⟩ := sk g D ρ π s
  obtain ⟨w, w383109, hw⟩ := t2 σ τ τ v m c
  obtain ⟨y', u, mu, w991243⟩ := (C.ex 3 σ three_pos dvd_rfl z).1 _ (T.wf _ _ _ _ w383109).1
  have o : ∀ x : w295602 D.n ℝ, w343542 (1 : w427199 D.n ℚ) *ᵥ x = x := fun x => by rw [w261683, one_mulVec]
  obtain ⟨β, w747348, w583709, w462446, -⟩ := hk D D (w964141 C) T σ 1 _ y' (π τ) u w (w603763 g D ρ π s T t1 D C) ⟨by simp, rfl, fun x => by simp,
    fun x p => Set.mem_of_eq_of_mem (o x) p⟩ mu (by rwa [o])
  obtain ⟨u', p, -⟩ := (v674970 D (w964141 C) _ _ _ _ mu).1
  obtain ⟨w', q, -⟩ := (v674970 D T _ _ _ _ w383109).1
  have w144888 : w966720 u := fun N N' a b => (p.w555095 N N' a b).1
  have w364621 : w966720 w := fun N N' a b => (q.w555095 N N' a b).1
  have w542239 : v080706 u * v080706 u' = 1 := (w001372 _ _).symm.trans ((w254000 fun N a => (p.inv N a).2).trans w762015)
  have w507647 : v080706 w * v080706 w' = 1 := (w001372 _ _).symm.trans ((w254000 fun N a => (q.inv N a).2).trans w762015)
  rw [w394899 w144888 w364621, w234091.w035830, mul_one] at w583709
  obtain ⟨β', i, i'⟩ := w786551 w747348.1 w747348.2.1
  obtain ⟨B, rfl⟩ := w490111 (β := β) (w364621.mul fun N N' a b => (p.w555095 N N' a b).2) (by rw [w001372, w583709, mul_assoc, w542239, mul_one])
  obtain ⟨B', rfl⟩ := w490111 (β := β') (w144888.mul fun N N' a b => (q.w555095 N N' a b).2) (by
    rw [w001372, ← mul_one (w234091.w693447 β'), ← w507647, w583709, ← mul_assoc, ← mul_assoc, ← w234091.w700150, i', w234091.w035830, one_mul])
  have gg : B * B' = 1 := w096662 ((w418333 _ _).trans (i.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have cg := (w545402 ((w966720.const B).mul w144888) w364621).2 (by rw [w001372, w302944, w583709])
  have ac : v089970 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ = (w343542 (w277309 B)).mulVec := funext fun x => congrArg (· *ᵥ x)
    (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have mk := ((v674970 D (w964141 C) _ _ _ _ mu).2.2.1 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ (((w229411 D 3).1 _).2 ⟨⟨fun x => w096662 (by
    rw [w418333, w418333, w762510, w762510, w680328]; exact w747348.2.2.1 _), ac ▸ (v473848 D D _ w747348).1⟩, w917721 (w125699
      (by simpa only [mul_one] using w204442 B w991243))
      (w917721 (cg 3 three_pos) (T.wf _ _ _ _ w383109).2.2.1)⟩)).1
  rw [ac, ← w462446] at mk
  obtain ⟨a, r⟩ := w981634 (p := l) (C := C) mk
  refine ⟨a, mk_iff.2 ⟨_, mk, r⟩, fun x => ?_⟩
  obtain ⟨E, e1, e2⟩ := w502884 (U := ⊤) (ρ := ρ) (m := 1) fun a _ => ((s.2.2.1 _).1 ⟨a, rfl⟩).imp fun _ e => by rw [e, Nat.cast_one, one_smul]
  simp only [Nat.cast_one, one_smul] at e1 e2
  have w504903 : ∀ x : w295602 D.n ℂ, x ∈ v015092 ⊤ := fun x => w101330.2 fun _ => trivial
  rw [← e2 _ (w504903 _), ← e2 _ (w504903 _)]
  refine (w023700 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (w399938 P)) ∘ₗ v153280 ℂ E) (LinearMap.mulRight ℂ (b.map (w399938 P)) ∘ₗ
    v153280 ℂ E ∘ₗ (a.map (w399938 P)).mulVecLin))).2 (fun x _ => ?_) (w504903 x)
  have e : b * v153280 _ E (w912599 _ x) = v153280 _ E (a *ᵥ w912599 _ x) * b := w529762 fun j => by
    have := w810138.w645496.w205267.1 (hw _ (v424999 (p := l) (j := j)) x _ _ (e1 _ trivial) (e1 _ trivial))
    have r₀ : ∀ x, w510753 j (v153280 _ E x) = v153280 _ E (toZModPow (p := l) j ∘ x) := fun x => w230028 _ x
    have r' : ∀ x, w810138.w645496.w293067 (l ^ j) (v153280 _ E x) = v153280 _ E (w912599 _ x) := fun x => w230028 _ x
    simp only [map_mul, r₀, r', hb, w089529] at this ⊢
    rwa [Ab.v040221 ((r j).trans (w014140.1 (cg _ v424999)))]
  change b.map (w399938 P) * v153280 ℂ E _ = v153280 ℂ E (_ *ᵥ _) * b.map (w399938 P)
  rw [w245890, ← w089529 (w399938 P), ← w230028, ← w230028, ← Matrix.map_mul, ← Matrix.map_mul, e]
omit hl in
theorem w637266 (w085608 : ∀ c : ℂ, (∀ σ : w509195, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (h : τ ∈ w810138.w499241 g) {N : Submodule ℂ (v460876 g ℂ)}
    (n1 : 1 ∈ N) (w570428 : ∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) (w074350 : ∀ t : w509195, ∀ a ∈ N, a.map t ∈ N) (w809400 : (w040329 τ).map ofReal ∈ N)
    {Λ : v460876 g ℂ} {x} (m : x ∈ v015092 (D.v804134 (π τ))) (e : ∀ z ∈ v015092 ⊤, Λ * w541791 ρ ℂ z - w541791 ρ ℂ z * Λ = w541791 ρ ℂ (ad D.L ℂ x *ᵥ z)) : Λ ∈ N := by
  have w504903 : ∀ x : w295602 D.n ℂ, x ∈ v015092 ⊤ := fun x => w101330.2 fun _ => trivial
  have hom := fun x z => w502533 (U := ⊤) (fun x _ z _ => s.2.2.2.1 x z) x (w504903 x) z (w504903 z)
  obtain ⟨r, p⟩ := w443571 (c := Λ - w541791 ρ ℂ x) fun A p => by
    obtain ⟨z, rfl⟩ := (s.2.1 A).1 p
    rw [RingHom.mapMatrix_apply, show (ρ z).map (Rat.castHom ℂ) = _ from (w356792 ρ ℂ z).symm]
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -((e _ (w504903 fun i => z i)).trans (hom _ _))
  rw [eq_add_of_sub_eq p]
  refine add_mem (N.smul_mem r n1) (w121806 (W := N.comap (w541791 ρ ℂ)) (fun z p => w572096 z ▸ (sInf_le ⟨fun a p b q => ?_, w318149.1
    (v467982 w085608 (W := N.comap (w541791 ρ ℂ)) (fun t w p =>
      Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (w504422 (t : ℂ →+* ℂ) ρ w).symm (w074350 t _ p))) (fun q p => w572096 q ▸ w382815 p) ?_)⟩ :
        D.v804134 (π τ) ≤ v024928 (Rat.castHom ℂ) (N.comap (w541791 ρ ℂ))) p) m)
  · exact w951401 (w608453 _ a b) (Submodule.mem_comap.2 (hom _ _ ▸ w570428 _ p _ q))
  · refine (N.smul_mem_iff (two_ne_zero (α := ℂ))).1 (Set.mem_of_eq_of_mem ?_ w809400)
    rw [w509512, s.2.2.2.2.2 τ h]
    exact Matrix.ext fun _ _ => (ofReal_mul 2 _).symm

end w581521.w260135.w892023
