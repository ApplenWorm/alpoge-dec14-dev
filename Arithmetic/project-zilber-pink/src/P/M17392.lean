import P.M14667
import P.M98873

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.R
open Matrix Complex Module w581521.L w581521.w234091 w581521.E w581521.LT w581521.E.w344946
open w926680 (w871141)

theorem w704880 {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] (φ : (ι → ℚ) →ₗ[ℚ] End ℚ M)
    (h : ∀ c b, φ c (φ c b) = 0 → φ c b = 0) : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧
      ∀ a, (∀ b, φ a (φ (c ·) b) = φ (c ·) (φ a b)) → ∀ b, φ (c ·) b = 0 → φ a b = 0 := by
  classical
  have k : ∀ c, finrank ℚ (LinearMap.ker (φ c)) = (φ c).charpoly.natTrailingDegree := fun c => by
    have : ∀ (j : ℕ) b, (φ c ^ j) b = 0 → φ c b = 0 := fun j => Nat.rec (fun b (u : b = 0) => by rw [u, map_zero])
      (fun j ih b u => h c b (ih _ ((LinearMap.congr_fun (pow_succ _ j) b).symm.trans u))) j
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, show (φ c).maxGenEigenspace 0 = LinearMap.ker (φ c) from Submodule.ext fun b => by
      simp only [End.mem_maxGenEigenspace, zero_smul, sub_zero]
      exact ⟨fun ⟨j, u⟩ => this j b u, fun u => ⟨1, u⟩⟩]
  obtain ⟨c, c1, c2⟩ : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧ φ.IsNilRegular (c ·) := by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero (Pi.basisFun ℚ ι) (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (finrank ℚ M + 1)).image Nat.cast) (fun i => ?_) fun x u => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ i).trans ((φ.polyCharpoly_coeff_isHomogeneous _ _ _
        (Nat.add_sub_cancel' φ.nilRank_le_finrank)).totalDegree_le.trans (Nat.sub_le _ _)))
    · choose c c1 c2 using fun i => Finset.mem_image.1 (u i)
      obtain rfl := funext c2
      exact (φ.polyCharpoly_coeff_eval (Pi.basisFun ℚ ι) _ _).trans (not_not.1 (z c fun i =>
        Nat.le_of_lt_succ (Finset.mem_range.1 (c1 i))))
  refine ⟨c, c1, fun a u => ?_⟩
  generalize (fun i => (c i : ℚ)) = t at c2 u
  obtain ⟨g, g1⟩ := ((φ t).domRestrict (LinearMap.range (φ t))).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2
    fun ⟨_, b, rfl⟩ v => Subtype.ext (h t b v))
  obtain ⟨μ, m⟩ := (End.finite_hasEigenvalue (g.comp ((φ a).domRestrict _))).exists_notMem
  have e : ∀ b, b ∈ LinearMap.ker (φ (a - μ • t)) ↔ φ a b = μ • φ t b := fun b => by simp [sub_eq_zero]
  have l : LinearMap.ker (φ (a - μ • t)) ≤ LinearMap.ker (φ t) := fun b v => by_contra fun d => m
    (End.hasEigenvalue_of_hasEigenvector (x := ⟨_, b, rfl⟩) ⟨End.mem_eigenspace_iff.2 (show g (φ a (φ t b)) = _ by
      rw [u, (e b).1 v, map_smul, map_smul]; exact congrArg _ (LinearMap.congr_fun g1 ⟨_, b, rfl⟩)),
        fun z => d (congrArg Subtype.val z)⟩)
  refine fun b v => ((e b).1 ((Submodule.eq_of_le_of_finrank_le l ?_).ge v)).trans (by rw [v, smul_zero])
  rw [k, k, (φ.isNilRegular_iff_natTrailingDegree_charpoly_eq_nilRank t).1 c2]
  exact φ.nilRank_le_natTrailingDegree_charpoly _

variable {D : w063846} {U V W 𝔱 : w508236 D.n} {x y : w295602 D.n ℝ} {e : w427199 D.n ℂ}
theorem w767327 {a : w295602 D.n ℚ} : w512442 D.n a ∈ v015092 W ↔ a ∈ W := ⟨fun h => w619814.1 (w990276.2 fun φ => by
  rw [w962482] at h; exact w101330.1 h (φ.comp (reCLM.toLinearMap.restrictScalars ℚ))), w451526⟩
theorem w263080 (h : x ∈ D.X) {a : w295602 D.n ℚ} (u : w776185 D x a) {z} (k : w059037 D.L (w512442 D.n a) (w059037 D.L (w512442 D.n a) z) = 0) :
    w059037 D.L (w512442 D.n a) z = 0 := by
  rw [w962482] at k ⊢
  exact (w313531 (l := 0) (v286093.w409743 h) u).2 k
theorem gen {ι : Type} [Fintype ι] (h : x ∈ D.X) {s : ι → w295602 D.n ℚ} (o : Submodule.span ℚ (Set.range s) = W) (k : ∀ a ∈ W, w776185 D x a) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ D.n) ∧ ∀ t, t = ∑ i, (c i : ℚ) • s i → t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ t = 0 →
      ∀ b, ad D.L ℚ t *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  have m : ∀ a, a ∈ W ↔ ∃ c : ι → ℚ, ∑ i, c i • s i = a := fun a => o ▸ Submodule.mem_span_range_iff_exists_fun ℚ
  obtain ⟨c, c1, c2⟩ := w704880 (toLin'.toLinearMap ∘ₗ w447472 D.L ℚ ∘ₗ Fintype.linearCombination ℚ s) fun c b
    (u : ad D.L ℚ (∑ i, c i • s i) *ᵥ ad D.L ℚ (∑ i, c i • s i) *ᵥ b = 0) => (w767327 (W := ⊥)).1 (Set.mem_of_eq_of_mem
      ((w894268 _ b).trans (w263080 h (k _ ((m _).2 ⟨c, rfl⟩)) (by rw [w059037, w059037, ← w894268, ← w894268, u, map_zero]))) (zero_mem (v015092 ⊥)))
  refine ⟨c, by simpa using c1, fun t e => ⟨(m t).2 ⟨_, e.symm⟩, fun a u v => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (m a).1 u
  subst e
  exact c2 a fun b => (v511422 (∑ i, a i • s i) (∑ i, (c i : ℚ) • s i) b).trans (by rw [v, w611040, zero_mulVec, zero_add]; rfl)
theorem w153599 (h : U ≤ D.w481399 V) : V ≤ D.w481399 U := fun a u => w860166.2 fun b v => by rw [w605519, w860166.1 (h v) a u, neg_zero]
theorem w048111 (l : W ≤ V) (c : W ≤ D.w481399 W) : ∃ 𝔱, W ≤ 𝔱 ∧ 𝔱 ≤ V ∧ 𝔱 ≤ D.w481399 𝔱 ∧ V ⊓ D.w481399 𝔱 ≤ 𝔱 := by
  obtain ⟨𝔱, a, m⟩ := exists_maximal_ge_of_wellFoundedGT (fun A => A ≤ V ∧ A ≤ D.w481399 A) W ⟨l, c⟩
  refine ⟨𝔱, a, m.1.1, m.1.2, fun z u => ?_⟩
  have k := (Submodule.span_singleton_le_iff_mem z _).2 u.2
  exact m.2 (y := 𝔱 ⊔ .span ℚ {z}) ⟨sup_le m.1.1 ((Submodule.span_singleton_le_iff_mem z _).2 u.1), sup_le (w153599 (sup_le m.1.2 k))
    (w153599 (sup_le (w153599 k) ((Submodule.span_singleton_le_iff_mem z _).2 (w566471.w684541.2 (w567354 z)))))⟩ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
theorem w819045 (l : U ≤ V) : v015092 U ≤ v015092 V := w121806.2 fun _ u => w451526 (l u)
theorem w370057 {z} : z ∈ v015092 (D.w481399 W) ↔ ∀ t ∈ W, w059037 D.L (w512442 D.n t) z = 0 := w101330.trans ⟨fun k t u => funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun ((w953561 t ▸ w881880 φ _ z :).trans (w860166.1 (k φ) t u)) i,
  fun k φ => w860166.2 fun t u => by rw [← w881880, ← w953561, show _ *ᵥ z = 0 from k t u]; exact funext fun _ => φ.map_zero⟩
theorem w130284 (h : x ∈ D.X) (m : x ∈ w398963 𝔱) (h1 : ∀ t ∈ 𝔱, ∀ b ∈ W, ad D.L ℚ t *ᵥ b ∈ W) (h2 : 𝔱 ≤ D.w481399 𝔱) (h3 : W ⊓ D.w481399 𝔱 ≤ 𝔱) :
    w873598 D.L (v015092 W) (v015092 𝔱) :=
  ⟨fun t u => ⟨w190160 h1 t u, fun _ v => w267521 (S := ⊥) (w370057.1 (w819045 h2 v)) t u⟩, fun _ u k => w819045 h3 (w227722.ge
    ⟨u, w370057.2 fun t v => w263080 h (w796401.1 (w663332 (h2 v)) x m) (k _ (w451526 v))⟩)⟩
theorem w437376 (h : x ∈ D.X) (m : x ∈ w398963 𝔱) (h2 : 𝔱 ≤ D.w481399 𝔱) (h3 : ⊤ ⊓ D.w481399 𝔱 ≤ 𝔱) : w873598 D.L ⊤ (v015092 𝔱) :=
  (eq_top_iff.2 fun x _ => Top.U.w205845 x : v015092 (⊤ : w508236 D.n) = ⊤) ▸ w130284 h m (fun _ _ _ _ => trivial) h2 h3
theorem w737563 {X : w427199 D.n ℂ} (h : X ∈ v325187 D.L ℂ) : X ∈ Submodule.span ℂ (w871141 '' w581521.W.w137743 D) := by
  let r := fun (K : Type) [Field K] => (⟨⟨fun v => of fun i j => v (finProdFinEquiv (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    w295602 (D.n * D.n) K →ₗ[K] w427199 D.n K)
  obtain ⟨v, rfl⟩ : ∃ v, r ℂ v = X := ⟨fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, Matrix.ext fun i j =>
    congrArg (fun p : _ × _ => X p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))⟩
  refine (w121806 (W := (v325187 D.L ℚ).toSubmodule.comap (r ℚ)) (S := (Submodule.span ℂ (w871141 '' w581521.W.w137743 D)).comap (r ℂ))).2
    (fun a u => Submodule.subset_span ⟨r ℚ a, w327887.1 u, rfl⟩) (w101330.2 fun φ => show (r ℂ v).map φ ∈ v325187 D.L ℚ from ?_)
  generalize r ℂ v = X at h
  exact w327887.2 fun a => Matrix.ext fun i j => by
    simpa only [w953561, mul_apply, map_apply, map_sum, mul_comm (X _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (φ _)]
      using congrArg φ (congrFun₂ (w327887.1 h (w512442 D.n a)) i j)
theorem v874003 (s : w496833 D.L (v015092 (v657442 D U))) (h : w609625 D.L (v015092 (v657442 D U)) e) : ∃ ε, w609625 D.L ⊤ ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (w871141 '' w581521.W.w137743 D) ∧ ∀ ω ∈ w581521.W.w137743 D, ∃ z : ℂ, ε * w871141 ω = z • ε := by
  obtain ⟨T, -, t1, t2⟩ := s.top.v989340
  obtain ⟨x, x1, w838305⟩ := h.ex
  obtain ⟨ε, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((t2 x trivial).trans_ne w838305)
  have f := (t1 ε).1 u
  have c : ε ∈ v325187 D.L ℂ := w327887.2 fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact f.v473848 s.top (fun _ _ => trivial) b
  obtain ⟨z, k, -⟩ := h.w481399 s c fun a v => (Submodule.span_le (p := (v015092 (v657442 D U)).comap ((mulVecBilin ℂ ℂ).flip a))).2
    (Set.image_subset_iff.2 fun _ w => w302763 (w327887.2 w) a v) (w737563 c)
  have z0 : z ≠ 0 := fun q => d (by rw [← x1, mulVec_mulVec, k, q, zero_smul, zero_mulVec])
  refine ⟨ε, f, smul_right_injective _ z0 (show z • _ = z • e by rw [← mul_smul_comm, ← k, ← mul_assoc, f.id]), w737563 c,
    fun ω w => (f.w481399 s.top (ω := w871141 ω) (w413334 (w327887.2 w)) fun _ _ => trivial).imp fun _ => And.right⟩
theorem w375690 (h : x ∈ D.X) (m : x ∈ w398963 𝔱) (σ : ℂ ≃+* ℂ) : σ ∘ (-I • v337716 x) ∈ v015092 𝔱 ∧ ∀ y, w059037 D.L (σ ∘ (-I • v337716 x))
    (w059037 D.L (σ ∘ (-I • v337716 x)) (w059037 D.L (σ ∘ (-I • v337716 x)) y)) = w059037 D.L (σ ∘ (-I • v337716 x)) y :=
  ⟨w400170 σ (Submodule.smul_mem _ _ (w318149 m)), w560509 σ fun y => by
    simp only [w059037, ← w275882]
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', w758509, smul_pow, w178239 (v286093.w409743 h), smul_neg, ← neg_smul,
      show -(-I) ^ 3 = -I by rw [neg_pow, I_pow_three]; ring]⟩

theorem w586355 (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w059456 : F.w406020) (on : w174642.w242089) (S : w911996) : w799856 S := fun X D U y ex => by
  have s := w569572 w485162 ex.1
  have key := fun e ε V x 𝔱 w148154 (h : w609625 D.L (v015092 (v657442 D U)) e) (h₀ : w609625 D.L ⊤ ε) (w221971 : ε * e = e) (a : D.w668408 V y)
    (o : ∀ a ∈ V, ∀ b ∈ v657442 D U, ad D.L ℚ a *ᵥ b ∈ v657442 D U) (w : x ∈ D.v460018 V y) (m : x ∈ w398963 w148154) (l : w148154 ≤ 𝔱) (l' : w148154 ≤ V)
    (c1 : 𝔱 ≤ D.w481399 𝔱) (c2 : ⊤ ⊓ D.w481399 𝔱 ≤ 𝔱) (w915672 : v657442 D U ⊓ D.w481399 w148154 ≤ w148154) =>
    w999186 X.lie.2.2.2.2.2.1 X.lie.2.2.1 s h h₀ w221971 (w437376 w.1 (w156905.2 l m) c1 c2) (w130284 w.1 m (fun t u => o t (l' u))
      (l.trans (w153599 (l.trans c1))) w915672) (w819045 l) (w375690 w.1 m) fun ι _ _ R r1 r2 w080042 => LinearMap.ext fun b =>
        have ho : w027524 D.L R (v015092 V) := fun a u b _ => r2 a (w190160 o a u) b
        (h.w069986 s b).elim fun c k => by
          rw [← r1, ← k.2, r1]
          exact w279171 X w924829 w497427 w485162 on ex (ex.2.1.trans (w731507 a)) ho
            (w534253.move a w ho fun σ => (w080042 σ).imp fun _ u => ⟨u.1, fun b _ => u.2 b⟩) c k.1
  refine ⟨?_, fun e V x 𝔱 f a o w t c l => ?_⟩
  · have n := w345817 ex.1.1
    have a := w072501 n
    obtain ⟨x, w, cm⟩ := closure_nonempty_iff.1 ⟨y, (w059456 D).2.2 _ y a⟩
    obtain ⟨w148154, a1, a2, a3, w560602⟩ := w048111 (w731507 ⟨w.1, a.2.1, sub_add_cancel x y ▸ add_mem w.2 a.2.2⟩) fun z v =>
      w860166.2 fun b u => cm.2.le (Submodule.subset_span ⟨b, u, z, v, rfl⟩)
    obtain ⟨𝔱, w747348, -, w462446, w810668⟩ := w048111 le_top a3
    have m := w156905.2 a1 (w958473 w.1).2.2
    obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (v657442 D U ⊓ w148154))
    obtain ⟨c, -, hc⟩ := gen w.1 hg fun b u => w796401.1 (w663332 (a3 u.2)) x m
    obtain ⟨c1, c2⟩ := hc _ rfl
    obtain ⟨T, -, t1, t2⟩ := s.v989340
    refine ⟨_, c1.1, fun b u => w850447 n (w215466.2 fun d v => w767327.1 ?_)⟩
    rw [w894268, ← t2 _ (w451526 v), mulVec_sum]
    refine sum_mem fun e f => ?_
    replace f := (t1 e).1 f
    obtain ⟨ε, e1, e2, -⟩ := v874003 s f
    obtain ⟨_, ⟨p, rfl⟩, q, w087246, w105579⟩ := Submodule.mem_sup.1 ((key e ε _ x 𝔱 w148154 f e1 e2 a (fun _ => w215466.1) w m w747348 a2 w462446 w810668
      fun z v => w560602 ⟨w215466.2 (n.2.1 z v.1), v.2⟩).1 (w512442 D.n b) fun t v v' => w267521 (S := ⊥) (fun z k => (w894268 z b).symm.trans (by
        rw [c2 z k (w860166.1 (a3 c1.2) z k.2) b u, map_zero])) t (w227722.ge ⟨v' ▸ f.le t, v⟩))
    rw [← w105579, w512220, add_mulVec, w605519 q, show ad D.L ℂ (e *ᵥ w512442 D.n d) *ᵥ q = 0 from (Submodule.mem_iInf _).1
      ((Submodule.mem_iInf _).1 w087246 _) ⟨_, rfl⟩, neg_zero, add_zero]
    exact s.sub _ (f.le _) _ (f.le _)
  · obtain ⟨ε, e1, e2, w694113, w033666⟩ := v874003 s (w887058.1 f)
    obtain ⟨-, w456038, σ, ν, w475049⟩ := key e ε V x 𝔱 𝔱 (w887058.1 f) e1 e2 a o w t.2.2 le_rfl l c.ge (inf_le_right.trans c.le)
      (inf_le_right.trans c.le)
    exact ⟨w456038, ε, σ, _, ν, e1.id, e2, w694113, w033666, rfl, w475049⟩

end w581521.w209888.R
