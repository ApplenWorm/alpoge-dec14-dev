import P.M10298
import P.M14815
set_option autoImplicit false

noncomputable section
namespace w249175.P.v268372
open Module Matrix Set
variable {ι T D Y : Type} {u v w : ι → Q}

theorem w657413 (h : w478944 u v) : w478944 v u := h.elim fun c p => ⟨c⁻¹, inv_ne_zero p.1, by rw [p.2, inv_smul_smul₀ p.1]⟩
theorem v636921 (h : w478944 u v) (h' : w478944 v w) : w478944 u w := by
  obtain ⟨c, p, rfl⟩ := h
  obtain ⟨c', q, rfl⟩ := h'
  exact ⟨c * c', mul_ne_zero p q, smul_smul _ _ _⟩
theorem w673435 (s : Q ≃+* Q) (h : w478944 u v) : w478944 (s ∘ u) (s ∘ v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨s c, (map_ne_zero s).2 p, funext fun i => map_mul s c (v i)⟩
theorem w768780 (h : w478944 u v) : w478944 (w401430 w u) (w401430 w v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨c, p, funext fun i => mul_left_comm (w i.1) c (v i.2)⟩
theorem w140995 {s s' : Q ≃+* Q} (h : w478944 (s ∘ u) (s' ∘ u)) (i o : ι) : s (u i / u o) = s' (u i / u o) := by
  obtain ⟨c, p, e⟩ := h
  have e' : ∀ j, s (u j) = c * s' (u j) := congrFun e
  rw [map_div₀, map_div₀, e', e', mul_div_mul_left _ _ p]
variable [Fintype ι]
theorem w212567 (h : w478944 u v) (n : ℕ) (p : w387038 n ι) : p ⬝ᵥ v454453 n u = 0 ↔ p ⬝ᵥ v454453 n v = 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  have e : v454453 n (c • v) = c ^ n • v454453 n v := funext fun j => by
    simp only [v454453, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, dotProduct_smul, smul_eq_zero, or_iff_right (pow_ne_zero n c0)]
theorem w444312 {y y' : Y → ι → Q} (φ : Y → Y) (h : ∀ z, w478944 (y' z) (y (φ z))) (n : ℕ) (A : Set Y) : w034899 n y' A = φ ⁻¹' w034899 n y (φ '' A) :=
  Set.ext fun z => forall_congr' fun p => imp_congr ((forall₂_congr fun a _ => w212567 (h a) n p).trans
    (forall_mem_image (p := fun a => p ⬝ᵥ v454453 n (y a) = 0)).symm) (w212567 (h z) n p)
theorem v762676 (s : Q ≃+* Q) (w : ι → Q) (n : ℕ) (p : w387038 n (ι × ι)) : ∃ p' : w387038 n ι, ∀ u, p ⬝ᵥ v454453 n (w401430 w (s ∘ u)) = s (p' ⬝ᵥ v454453 n u) := by
  classical
  refine ⟨∑ j, Pi.single (Prod.snd ∘ j) (s.symm (p j * v454453 n w (Prod.fst ∘ j))), fun u => ?_⟩
  rw [sum_dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_dotProduct, map_mul, s.apply_symm_apply]
  simp only [v454453, w401430, map_prod, Finset.prod_mul_distrib, Function.comp_apply, mul_assoc]

variable [AddCommGroup T] [AddCommGroup D] {k : w036667} {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T}

theorem v122109 (w192420 : w522907) (w670872 : w994896) (M : w794653 k R β x ξ τ) (x0 : ∀ a, x a ≠ 0) {s : Q ≃+* Q} {Z l : ℕ} {S : Set T} {t U : ℝ} (w379032 : w049370 x R)
    (w512847 : finrank ℚ k + 1 ≤ Z) (w942729 : w943200 k x S t U) (w628036 : ∀ a ∈ AddSubgroup.closure S, w878349 k (x a)) (w456816 : w385834 k s (U / Z)) (pl : l.Prime) {b : T} (hb : l • b = 0)
    (hU : ((Z * l ^ (R + 1) : ℕ) : ℝ) ^ w731930 4 R * (t + 1) ≤ U) (h : ∀ n ≤ (Z * l ^ (R + 1)) ^ w731930 3 R,
      w034899 n (w351761 x s) (v201174 (AddSubgroup.closure S) b) = w034899 n (w351761 x s) (v201174 (AddSubgroup.closure S) 0)) : b = 0 := by
  classical
  have := M.fd
  have : NeZero l := ⟨pl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Q l
  obtain ⟨P, hP, H⟩ := w456816
  choose! a σ h1 h2 h3 using H
  choose ρ hρ using w670872 ι T D k R β x ξ τ M
  obtain ⟨C, c1, c2⟩ : ∃ C : Finset (T × Q), C.card ≤ l ^ (R + 1) ∧ ∀ (c : T) (γ : Q ≃+* Q), l • c = 0 → (c, γ ζ) ∈ C := by
    have e := w379032.2 l pl.pos
    have f := finite_of_encard_le_coe e
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at e
    refine ⟨f.toFinset ×ˢ (Polynomial.nthRoots l (1 : Q)).toFinset, ?_, fun c γ z => Finset.mem_product.2 ⟨f.mem_toFinset.2 z,
      Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots pl.pos).2 (by rw [← map_pow, hζ.pow_eq_one, map_one]))⟩⟩
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul e ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots l 1))
  have ex : ∀ p, ∃ r : T ≃+ T, p ∈ P → ∀ c, w478944 (σ p ∘ x c) (s ∘ x (r c)) := fun p => by
    by_cases m : p ∈ P
    · refine ⟨ρ ((σ p).trans s.symm) fun z e => by rw [RingEquiv.trans_apply, h3 p m z e, s.symm_apply_apply], fun _ c => w657413 (v636921 (w673435 s (hρ _ _ c)) ?_)⟩
      exact ⟨1, one_ne_zero, funext fun i => (s.apply_symm_apply _).trans (one_mul _).symm⟩
    · exact ⟨.refl T, fun m' => (m m').elim⟩
  choose r hr using ex
  have w752523 : (0 : ℝ) < Z := Nat.cast_pos.2 (by omega)
  obtain ⟨q, hq, P', w247127, w187560⟩ := w546767 P C (fun p => ((r p).symm b, σ p ζ)) (fun p => Real.log p) (fun p _ => c2 _ _ (by rw [← map_nsmul, hb, map_zero]))
    (div_pos (one_pos.trans_le w942729.2.1) w752523) c1 hP
  obtain ⟨c, rfl⟩ := (r q).surjective b
  have hc : l • c = 0 := (r q).injective (by rw [map_nsmul, hb, map_zero])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (x0 c)
  obtain ⟨k', w456038, w475049, w303567, w824431, w353047⟩ := w397363 (k := k) ((finite_range fun i => x c i / x c o).insert ζ) C (fun γ e => (ρ γ e c, γ ζ))
    (fun γ e => c2 _ _ (by rw [← map_nsmul, hc, map_zero])) fun γ e γ' e' z => forall_mem_insert.2 ⟨congrArg Prod.snd z, forall_mem_range.2 fun i =>
      w140995 (v636921 (w657413 (hρ γ e c)) (by rw [show ρ γ e c = ρ γ' e' c from congrArg Prod.fst z]; exact hρ γ' e' c)) i o⟩
  have fx : ∀ g ∈ AddSubgroup.closure S, r q g = g := fun g m => by
    obtain ⟨y, w223984, y2⟩ := w628036 g m
    have e : σ q ∘ y = s ∘ y := funext fun i => h3 q hq _ (w223984 i)
    have e1 := w673435 s.symm (v636921 (w657413 (hr q hq g)) (v636921 (e ▸ w673435 (σ q) y2) (w657413 (w673435 s y2))))
    have e2 : ∀ z : ι → Q, s.symm ∘ s ∘ z = z := fun z => funext fun i => s.symm_apply_apply _
    rw [e2, e2] at e1
    exact M.inj _ _ e1
  have im : ∀ g, (fun z : T × T => (z.1, r q z.2)) '' v201174 (AddSubgroup.closure S) g = v201174 (AddSubgroup.closure S) (r q g) := fun g =>
    (image_image _ _ _).trans (image_congr fun z m => by rw [map_add, fx z m])
  have l1 : l ≤ l ^ (R + 1) := Nat.le_self_pow (Nat.succ_ne_zero R) l
  rw [w192420 ι T D k R β x ξ τ M k' (σ q) l (Z * l ^ (R + 1)) c ζ S t U w456038 w303567
    ((add_le_add (w824431.trans (Nat.mul_le_mul_left _ c1)) l1).trans ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ w512847)))
    ⟨w942729.1, w942729.2.1, fun g m => ⟨(w942729.2.2.1 g m).1.imp fun y e => ⟨fun i => w456038 (e.1 i), e.2⟩, (w942729.2.2.1 g m).2⟩, w942729.2.2.2⟩ hU
    ⟨P', by rw [Nat.cast_mul, ← div_div]; exact w247127, fun p m => ⟨a p (w187560 p m).1, σ p, h1 p (w187560 p m).1, h2 p (w187560 p m).1, w353047 _ _
      (fun z e => (h3 p (w187560 p m).1 z e).trans (h3 q hq z e).symm) (forall_mem_insert.2 ⟨congrArg Prod.snd (w187560 p m).2, forall_mem_range.2 fun i =>
        w140995 (v636921 (hr p (w187560 p m).1 c) ?_) i o⟩)⟩⟩ pl hc hζ (w475049 (mem_insert _ _))
    ⟨fun i => x c i / x c o, fun i => w475049 (mem_insert_of_mem _ ⟨i, rfl⟩), x c o, ho, funext fun i => (mul_div_cancel₀ _ ho).symm⟩ fun n e => ?_, map_zero]
  · have e : (r p).symm (r q c) = (r q).symm (r q c) := congrArg Prod.fst (w187560 p m).2
    rw [(r q).symm_apply_apply, (r p).symm_apply_eq] at e
    rw [← e]
    exact w657413 (hr q hq c)
  · have f := w444312 (y := w351761 x s) (y' := w351761 x (σ q)) (fun z => (z.1, r q z.2)) (fun z => w768780 (hr q hq z.2)) n
    rw [f, f, im, im, map_zero, h n e]

end w249175.P.v268372

open w249175 w249175.P.v268372 Set in
theorem w249175.P.v569334 (w661475 : w249175.w573538) (mod : w249175.v824674) (w884758 : w249175.w214240) (w192420 : w249175.w522907) (w482155 : w249175.w357598) (w457624 : w249175.w296086) (w388209 : w249175.w584708) (w670872 : w249175.w994896) : w249175.w220639 := by
  intro ι T D _ _ _ k R β x ξ τ M s Z S t U w379032 w512847 w942729 hU w456816 b hb _
  have := M.fd
  obtain ⟨L, G, E, w012489, -⟩ := mod ι T D k R β x ξ τ M
  have w485342 := (w884758 ι T x L E.w778835).2 k E.w824653
  have w628036 : ∀ a ∈ AddSubgroup.closure S, w878349 k (x a) := fun a m => by
    induction m using AddSubgroup.closure_induction with
    | mem a m => exact (w942729.2.2.1 a m).1
    | zero => exact w012489
    | add a c _ _ p q => exact (w485342 a c p q).1
    | neg a _ p => rw [← zero_sub]; exact (w485342 0 a w012489 p).2
  obtain ⟨L', w144888⟩ := (w482155 ι T x L s E.w778835).1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (T × T), (Δ : Set (T × T)) = v201174 (AddSubgroup.closure S) 0 :=
    ⟨(AddSubgroup.closure S).map ((AddMonoidHom.id T).prod (.id T)), image_congr fun a _ => Prod.ext rfl (add_zero a).symm⟩
  choose H h1 h2 h3 using fun e => w457624 (ι × ι) (T × T) (w351761 x s) L' Δ e w144888
  have m0 : ∀ e, (0, b) ∈ H e := fun e => h2 e fun p z => hb _ p fun a m => z a (h1 e (hΔ.ge m))
  have w749787 : 2 ≤ Z := (Nat.succ_le_succ Module.finrank_pos).trans w512847
  have key : ∀ l c, l.Prime → l ≤ (4 * (Z * 2 ^ (R + 1)) ^ w731930 3 R + β + 2) ^ 2 ^ Fintype.card ι → l • c = 0 → (0, c) ∈ H ((Z * l ^ (R + 1)) ^ w731930 3 R) → c = 0 :=
    fun l c pl le z m => by
      have a1 := w661475.2.1 4 R
      have a2 := w661475.1 4 5 R R (Nat.le_succ 4) le_rfl
      have a3 := w661475.1 3 4 R R (Nat.le_succ 3) le_rfl
      have w560602 : 2 ≤ w731930 4 R := ((by decide : 2 ≤ 65536).trans (Nat.le_add_left _ R)).trans a1
      have w531508 : 2 ^ R ≤ w731930 5 R := ((Nat.pow_le_pow_left w560602 R).trans (Nat.pow_le_pow_right (two_pos.trans_le w560602) ((Nat.le_add_right R _).trans a1))).trans
        (up w560602 (w661475.2.2.1 4 R _ le_rfl))
      have w142267 := v952775 w749787 M.le.1 (((Nat.add_le_add_left (by decide : 9 ≤ 65536) R).trans a1).trans a2) (a3.trans a2) a2 w531508
        (up (w560602.trans a2) (w661475.2.2.1 5 R _ le_rfl)) le
      refine v268372.v122109 w192420 w670872 M E.w778835.ne w379032 w512847 w942729 w628036 w456816 pl z (le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg w942729.1 zero_le_one)) hU) fun n e => ?_
      · rw [← Nat.cast_pow, ← Nat.cast_pow]
        exact Nat.cast_le.2 w142267
      · have f := h3 _ _ m n e
        rw [hΔ, show (· + ((0 : T), c)) '' v201174 (AddSubgroup.closure S) 0 = v201174 (AddSubgroup.closure S) c from
          (image_image _ _ _).trans (image_congr fun a _ => Prod.ext (add_zero a) (congrArg (· + c) (add_zero a)))] at f
        exact f
  have hk : ∀ A : AddSubgroup (T × T), ∃ K : AddSubgroup T, ∀ c, c ∈ K ↔ (0, c) ∈ A := fun A => ⟨A.comap (AddMonoidHom.inr T T), fun _ => Iff.rfl⟩
  generalize w731930 3 R = w823203 at key
  obtain ⟨K, hK⟩ := hk (H ((Z * 2 ^ (R + 1)) ^ w823203))
  have w067778 : w034899 (4 * (Z * 2 ^ (R + 1)) ^ w823203) x K ⊆ K := fun c m => (hK c).2 (h2 _ fun p z => by
    obtain ⟨p', e⟩ := v762676 s (x 0) _ p
    exact (e (x c)).trans ((map_eq_zero s).2 (m p' fun a u => (map_eq_zero s).1 ((e (x a)).symm.trans (z (0, a) ((hK a).1 u))))))
  have w413455 := w379032.1 K (fun c m => w067778 (m _)) fun c m z => key 2 c Nat.prime_two
    ((Nat.le_add_left 2 _).trans (Nat.le_self_pow (pow_ne_zero _ two_ne_zero) _)) z ((hK c).1 m)
  by_contra w277002
  obtain ⟨l, n, pl, le, z, nz⟩ := w844389 (w388209 ι T x β _ K E.w778835.ne M.inj M.cut w067778 w413455) ((hK b).2 (m0 _)) w277002
  refine nz (key l _ pl le z ?_)
  have := nsmul_mem (m0 ((Z * l ^ (R + 1)) ^ w823203)) n
  rwa [Prod.smul_mk, smul_zero] at this
