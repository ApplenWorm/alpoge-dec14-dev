import P.M39599
import P.M88619

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.B
open Matrix NumberField Module L w608183.w123324
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 w767836 v734540 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w972854)
open w926680 (w871141)
section
variable {X a b : ℝ} {e f : ℕ} (x : 2 ≤ X)
include x
theorem w407332 (p : a ≤ X ^ e) (q : b ≤ X ^ f) : a + b ≤ X ^ (e + f + 1) := by
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_right e f)
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_left f e)
  rw [pow_succ]; nlinarith [pow_pos (two_pos.trans_le x) (e + f)]
theorem w380233 (p : a ≤ X ^ e) (q : b ≤ X ^ f) (o : 0 ≤ b := by positivity) : a * b ≤ X ^ (e + f) :=
  pow_add X e f ▸ mul_le_mul p q o (pow_pos (two_pos.trans_le x) e).le
theorem w693794 (c : ℕ) : (c : ℝ) ≤ X ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ two_pos.le x c)
omit x in
theorem w541109 (p : a ≤ X ^ e) (k : ℕ) (o : 0 ≤ a := by positivity) : a ^ k ≤ X ^ (e * k) := pow_mul X e k ▸ pow_le_pow_left₀ o p k
end
theorem w147386 {G β : Type} [Group G] [Finite β] (H : Subgroup G) (f : G → β) (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ Nat.card β := by
  have i : Function.Injective fun q : G ⧸ H => f q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (h _ _ e)
  have := Finite.of_injective _ i
  exact ⟨Subgroup.index_ne_zero_of_finite, Nat.card_le_card_of_injective _ i⟩
theorem w606698 (n N : ℕ) : Nat.card (w427199 n (ZMod N)) = N ^ n ^ 2 := (Nat.card_congr of.symm).trans (by simp [Nat.card_fun, ← pow_mul, pow_two])
theorem w767022 {α : Type} {S : Set α} (f : α → ℕ) {n : ℕ} (h : ∀ a, f a ≤ n) (o : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, f b ≤ f a :=
  have b : BddAbove (f '' S) := ⟨n, by rintro _ ⟨a, -, rfl⟩; exact h a⟩
  let ⟨a, p, e⟩ := Nat.sSup_mem (o.image f) b; ⟨a, p, fun c q => (le_csSup b ⟨c, q, rfl⟩).trans_eq e.symm⟩
theorem w545402 {n N : ℕ} (o : 0 < N) {A B : w427199 n ℤ} :
    w217210 N A B ↔ ∀ (l : ℕ) [Fact l.Prime], w732326 ‖(N : ℚ_[l])‖ (v734540 (l := l) (w277309 A) - v734540 (w277309 B)) := by
  have e : ∀ (l : ℕ) [Fact l.Prime], v734540 (l := l) (w277309 A) - v734540 (w277309 B) = (w277309 (A - B)).map (Rat.castHom _) := fun l _ =>
    Matrix.ext fun i j => by simp [v734540, w277309]
  have := w842970 (A := w277309 (A - B)) N (by positivity) (r := fun l => ‖(N : ℚ_[l])‖) fun l => by simp
  refine ⟨fun h l p => ?_, fun h i j => ?_⟩
  · choose c h using h
    rw [e]; exact this.2 ⟨of c, Matrix.ext fun i j => by simp [w277309, h]⟩ ⟨l, p.out⟩
  · obtain ⟨c, h⟩ := this.1 fun l => by rw [← e]; exact h l
    exact ⟨c i j, by exact_mod_cast (show (N : ℚ) * (c i j : ℚ) = ((A - B) i j : ℤ) from congrFun₂ h i j).symm⟩
theorem w183225 {k : w870640} {σ : w509195} : σ ∈ w239167 k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
theorem w455086 {k k' : w870640} (h : k ≤ k') : w239167 k' ≤ w239167 k := fixingSubgroup_antitone _ _ h
theorem w086941 (k : w870640) [FiniteDimensional ℚ k] : NumberField k := ⟨⟩
section
variable {k : w870640} {A B : Subgroup (w239167 k)} {r r' : ℕ}
def v522024 (A : Subgroup (w239167 k)) : Prop := ∃ k' : w870640, FiniteDimensional ℚ k' ∧ ∀ σ : w239167 k, σ.1 ∈ w239167 k' → σ ∈ A
def w733712 (r : ℕ) (A : Subgroup (w239167 k)) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : w239167 k), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → w810138.w527224.w521768 O σ.1 → σ ∈ A
theorem v522024.v467638 (a : v522024 A) (b : v522024 B) : v522024 (A ⊓ B) := by
  obtain ⟨⟨k₁, _, a⟩, k₂, _, b⟩ := And.intro a b
  exact ⟨k₁ ⊔ k₂, inferInstance, fun σ h => ⟨a σ (w455086 le_sup_left h), b σ (w455086 le_sup_right h)⟩⟩
theorem v522024.mono (a : v522024 A) (h : A ≤ B) : v522024 B := a.imp fun _ a => ⟨a.1, fun σ b => h (a.2 σ b)⟩
theorem w733712.mono (a : w733712 r A) (h : A ≤ B) (d : r ∣ r') : w733712 r' B := fun q O σ p n v i => h (a q O σ p (mt (·.trans d) n) v i)
theorem w435785 {N : Subgroup w509195} (a : w581013 r N) (d : r ∣ r') : w581013 r' N := fun q O σ p n => a q O σ p (mt (·.trans d) n)
theorem w088592 (w378702 : w621504) (k : w870640) [FiniteDimensional ℚ k] : ∃ r, 0 < r ∧ w581013 r (w239167 k) :=
  have := w086941 k; ⟨_, Int.natAbs_pos.2 (discr_ne_zero k), (w378702 k).2⟩
theorem v522024.v498322 (w378702 : w621504) (a : v522024 A) : A.index ≠ 0 := by
  obtain ⟨k', _, a⟩ := a
  have := w086941 k'
  have : (w239167 k').FiniteIndex := ⟨(w378702 k').1 ▸ finrank_pos.ne'⟩
  exact (Subgroup.finiteIndex_of_le (H := (w239167 k').subgroupOf (w239167 k)) a).index_ne_zero
theorem v485645 (w102136 : w108477) (w378702 : w621504) : ∃ c : ℕ, ∀ (k : w870640) [FiniteDimensional ℚ k] (A : Subgroup (w239167 k)) (τ : w239167 k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → v522024 A → w581013 r (w239167 k) → w733712 r A → ∃ (p : ℕ) (v : w793557 p), ∃ g ∈ A, w293723.w686899 v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := w102136.imp fun c h k _ A τ r n w575353 ⟨k', _, o⟩ u u' => by
  have := w086941 k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (w239167 k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, w455086 le_sup_left m⟩, o _ (w455086 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) w575353
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (w378702 k).1] using f⟩
end
section
variable {D : w063846} {C : D.v410370} {k : w870640} {y : w295602 D.n ℝ} (R : w878481 C k y) {M N : ℕ} {σ τ s : w239167 k}
theorem w488808 (l : ℕ) [Fact l.Prime] (σ : w239167 k) : w490593 D.L (R.ϱ l σ) := (R.ex σ).elim fun u h => (R.lim σ u h l).1
variable {R}
theorem w174229 (h : R.w915899 N σ τ) (a b : w239167 k) : R.w915899 N (a * σ * b) (a * τ * b) := fun l _ => by
  have := (w779333.mul (v := w972854 l) (w488808 R l a).2.1 (h l) one_pos.le (norm_nonneg _)).mul (w488808 R l b).2.1 (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at this
theorem w373167 (h : R.w915899 N σ τ) : R.w915899 N τ σ := fun l _ => neg_sub (R.ϱ l σ) _ ▸ w612345 (v := w972854 l) (h l)
theorem w063135 (h : R.w915899 N σ τ) (h' : R.w915899 N τ s) : R.w915899 N σ s := fun l _ =>
  sub_add_sub_cancel (R.ϱ l σ) (R.ϱ l τ) _ ▸ w779333.add (v := w972854 l) (h l) (h' l)
variable (R) in
def K (N : ℕ) : Subgroup (w239167 k) where
  carrier := {σ | R.w915899 N σ 1}
  one_mem' l _ i j := by simp
  mul_mem' {a b} p q := w063135 (by simpa using w174229 p 1 b) q
  inv_mem' {a} p := w373167 (by simpa using w174229 p a⁻¹ 1)
instance : (K R N).Normal := ⟨fun a p g => show R.w915899 _ _ 1 by simpa using w174229 p g g⁻¹⟩
theorem w873735 : R.w915899 N σ τ ↔ τ⁻¹ * σ ∈ K R N :=
  ⟨fun h => show R.w915899 _ _ 1 by simpa using w174229 h τ⁻¹ 1, fun h => by simpa using w174229 h τ 1⟩
theorem w755441 (h : M ∣ N) : K R N ≤ K R M := fun _ a l _ i j => (a l i j).trans (w709720 h)
theorem w701691 {l j : ℕ} [Fact l.Prime] (h : σ ∈ K R (l ^ j)) : w732326 (‖(l : ℚ_[l])‖ ^ j) (R.ϱ l σ - 1) := by simpa using h l
theorem w305471 {n l : ℕ} [Fact l.Prime] {r : ℝ} {X Y A B : w427199 n ℚ_[l]} (p : w732326 r (X - A)) (q : w732326 r (Y - B)) : w732326 r (X - Y) ↔ w732326 r (A - B) :=
  ⟨fun h => (by abel : -(X - A) + (X - Y) + (Y - B) = A - B) ▸ (w779333.add (v := w972854 l) (w612345 p) h).add q, fun h =>
    (by abel : X - A + (A - B) + -(Y - B) = X - Y) ▸ (w779333.add (v := w972854 l) p h).add (w612345 q)⟩
theorem w494461 (o : 0 < N) {u} (h : C.w180751 σ.1 y y u) : σ ∈ K R N ↔ w217210 N (u N) 1 := (forall₂_congr fun (l : ℕ) (_ : Fact l.Prime) => by
  exact w305471 ((R.lim σ u h l).2 N o) fun i j => by simp [v734540, w277309, one_apply]).trans (w545402 o).symm
variable (R)
theorem w957964 (o : 0 < N) : (K R N).index ≠ 0 ∧ (K R N).index ≤ N ^ D.n ^ 2 := by
  choose u h using R.ex
  have : NeZero N := ⟨o.ne'⟩
  exact w606698 D.n N ▸ w147386 _ (fun σ => (u σ N).map Int.cast) fun a b e => w873735.1 fun l _ =>
    (w305471 ((R.lim b _ (h b) l).2 N o) ((R.lim a _ (h a) l).2 N o)).2 ((w545402 o).1 (fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)) l)
theorem w642305 (o : 0 < N) : v522024 (K R N) := (R.w955998 N o).imp fun _ a => ⟨a.1, fun σ m => (a.2 σ m).elim fun _ b => (w494461 o b.1).2 b.2⟩
end
section
variable {n : ℕ} {F : Type} [Field F]
theorem v394629 {A : Type} [Ring A] {ε a b c d : A} (e : ε * ε = ε) (p : Commute ε a) (q : Commute ε c) :
    (ε * a + (1 - ε) * c) * (ε * b + (1 - ε) * d) = ε * (a * b) + (1 - ε) * (c * d) := by
  have r : ∀ x, ε * (ε * x) = ε * x := fun x => by rw [← mul_assoc, e]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_assoc, ← p.left_comm, ← q.left_comm, r]; abel
theorem w529855 {A : Type} [Ring A] {ε a : A} (e : ε * ε = ε) (p : Commute ε a) (b : A) :
    (ε * a + (1 - ε)) * (ε * b + (1 - ε)) = ε * (a * b) + (1 - ε) := by
  simpa only [mul_one] using v394629 (b := b) (d := 1) e p (Commute.one_right ε)
theorem w149089 {F' : Type} [Field F'] (i : F →+* F') (A : w427199 n F) (P : Polynomial F) :
    (Polynomial.aeval A P).map i = Polynomial.aeval (A.map i) (P.map i) :=
  Polynomial.map_aeval_eq_aeval_map (ψ := i.mapMatrix) (RingHom.ext fun x => Matrix.ext fun a b => by
    simp [algebraMap_matrix_apply, apply_ite i]) P A
theorem w437417 {F' : Type} [Field F'] (i : F →+* F') {A x : w427199 n F} (h : x ∈ Algebra.adjoin F {A}) : x.map i ∈ Algebra.adjoin F' {A.map i} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨P, rfl⟩ := h
  exact ⟨_, (w149089 i A P).symm⟩
theorem w154936 {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (A : w427199 n ℚ) : (v734540 A).map i = w871141 A := Matrix.ext fun _ _ => map_ratCast i _
variable {ε g : w427199 n ℂ}
theorem w277590 (g : w427199 n ℂ) : w214344 g ≤ n := by
  classical
  rw [w214344, show spectrum ℂ g = ↑g.charpoly.roots.toFinset from Set.ext fun x => by
    simp [mem_spectrum_iff_isRoot_charpoly, g.charpoly_monic.ne_zero], Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by simp))
theorem w233776 (e : ε * ε = ε) (c : Commute ε g) (u : IsUnit g) (t : w447817 g) {m : ℕ} (o : 0 < m) :
    w214344 (ε * g ^ m + (1 - ε)) = w214344 (ε * g + (1 - ε)) := by
  have p : ∀ m : ℕ, ε * g ^ m + (1 - ε) = (ε * g + (1 - ε)) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m h => rw [pow_succ', pow_succ', ← h, w529855 e c]
  have s : ∀ μ ∈ spectrum ℂ (ε * g + (1 - ε)), ∃ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, z.1 = μ := fun μ a => by
    obtain rfl | d := eq_or_ne μ 1
    · exact ⟨1, one_mem _, rfl⟩
    have : μ ∈ spectrum ℂ g := fun b => a <| by
      have k := (Algebra.commutes μ ε).symm
      have := v394629 (b := algebraMap ℂ _ μ - 1) (d := algebraMap ℂ _ μ - g) e (Commute.sub_right k c) (Commute.sub_right k (.one_right ε))
      rw [show ε * (algebraMap ℂ _ μ - g) + (1 - ε) * (algebraMap ℂ _ μ - 1) = algebraMap ℂ _ μ - (ε * g + (1 - ε)) by noncomm_ring,
        show algebraMap ℂ (w427199 n ℂ) μ - 1 = algebraMap ℂ _ (μ - 1) by simp, Algebra.commutes (μ - 1), ← add_mul, add_sub_cancel, one_mul] at this
      have w := (isUnit_iff_isUnit_det _).1 (this ▸ IsUnit.mul b ((sub_ne_zero.2 d).isUnit.map _))
      rw [det_mul] at w
      exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left w)
    exact ⟨.mk0 μ (spectrum.ne_zero_of_mem_of_unit (a := u.unit) this), Subgroup.subset_closure this, rfl⟩
  rw [p, w214344, spectrum.map_pow_of_pos _ o]
  refine Set.InjOn.ncard_image fun μ a ν b h => ?_
  obtain ⟨⟨z, a', rfl⟩, w, b', rfl⟩ := And.intro (s μ a) (s ν b)
  exact congrArg Units.val (div_eq_one.1 (t _ (div_mem a' b') (isOfFinOrder_iff_pow_eq_one.2 ⟨m, o, by
    rw [div_pow, div_eq_one]; exact Units.ext h⟩)))
theorem w506057 {W A B : w427199 n ℂ} (u : IsUnit W) (c : Commute ε W) (h : W * A = B * W) : w214344 (ε * B + (1 - ε)) = w214344 (ε * A + (1 - ε)) := by
  obtain ⟨W, rfl⟩ := u
  rw [w214344, w214344, ← spectrum.units_conjugate (u := W) (a := ε * A + _), (W.mul_inv_eq_iff_eq_mul (c := ε * B + (1 - ε))).2]
  rw [mul_add, add_mul, mul_assoc, ← h, c.left_comm, mul_sub, sub_mul, c.eq, mul_one, one_mul]
open MvPolynomial in
theorem w367289 (h : w289900) (ε : w427199 n ℂ) : ∃ d, ∀ g : w427199 n ℂ, ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, Q.totalDegree ≤ d ∧
    eval (fun a => g a.1 a.2) Q ≠ 0 ∧ ∀ g' : w427199 n ℂ, eval (fun a => g' a.1 a.2) Q ≠ 0 → w214344 (ε * g + (1 - ε)) ≤ w214344 (ε * g' + (1 - ε)) := by
  choose 𝒬 q using h n
  choose s s1 s2 using fun m => (Submodule.fg_span_iff_fg_span_finset_subset (𝒬 m)).1 (IsNoetherian.noetherian (Ideal.span (𝒬 m)))
  let f : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n × Fin n) ℂ :=
    aeval fun a => ∑ j, C (ε a.1 j) * X (j, a.2) + C ((1 - ε) a.1 a.2)
  have e : ∀ (g : w427199 n ℂ) Q, eval (fun a => g a.1 a.2) (f Q) = aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q := fun g Q =>
    (comp_aeval_apply _ ((aeval fun a : _ × _ => g a.1 a.2).restrictScalars ℤ) Q).trans (by simp [mul_apply])
  refine ⟨(Finset.range n).sup fun m => (s m).sup fun Q => (f Q).totalDegree, fun g => ?_⟩
  obtain o | ⟨m, o⟩ := (w214344 (ε * g + (1 - ε))).eq_zero_or_eq_succ_pred.imp_right fun a => Exists.intro (p := fun m => _ = Nat.succ m) _ a
  · exact ⟨1, by simp, by simp, fun _ _ => o ▸ Nat.zero_le _⟩
  obtain ⟨Q, a, b⟩ : ∃ Q ∈ s m, aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q ≠ 0 := by
    by_contra! c
    exact absurd ((q m ℂ _).2 fun Q a => (Submodule.span_le (p := RingHom.ker (aeval _))).2 c ((s2 m).le (Submodule.subset_span a)))
      (not_le.2 (m.lt_succ_self.trans_eq o.symm))
  exact ⟨f Q, Finset.le_sup_of_le (Finset.mem_range.2 (o.ge.trans (w277590 _))) (Finset.le_sup (f := fun Q => (f Q).totalDegree) a), e g Q ▸ b,
    fun g' c => o.le.trans (not_le.1 fun d => c ((e g' Q).trans ((q m ℂ _).1 d Q (s1 m a))))⟩
end
section
variable {D : w063846} {C : D.v410370} {k : w870640} {y : w295602 D.n ℝ} {R : w878481 C k y} {σ : w239167 k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) {ε : w427199 D.n ℂ}
theorem w289356 (log : w938007) (h : σ ∈ K R (l ^ 2)) {a} (p : w435135 D.L (R.ϱ l σ) a) : R.ϱ l σ ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a} :=
  ((log _ _ l _ ⟨_, D.mem⟩ (w488808 R l σ)).2 a p).2.2 fun a b => (w701691 h a b).trans_lt (by
    rw [← Padic.norm_p]; exact pow_lt_self_of_lt_one₀ (w285094 (Fact.out : l.Prime).pos) Padic.norm_p_lt_one one_lt_two)
theorem w390663 (log : w938007) (h : σ ∈ K R (l ^ 2)) (e : v785893 D ε) : Commute ε ((R.ϱ l σ).map i) :=
  (log _ _ l _ ⟨_, D.mem⟩ (w488808 R l σ)).1.elim fun _ p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (w437417 i (w289356 log h p)) (by rw [w600122]; exact e.2.1 _)
theorem w227850 (w408590 : v512523) (log : w938007) (h : σ ∈ K R (l ^ 2)) (e : v785893 D ε) {m : ℕ} (o : 0 < m) :
    w733006 i ε (R.ϱ l (σ ^ m)) = w733006 i ε (R.ϱ l σ) := by
  rw [w733006, map_pow, Matrix.map_pow]
  exact w233776 e.1 (w390663 i log h e) ((w488808 R l σ).1.1.map i.mapMatrix) ((w408590 _).1 l i _ (w701691 h)) o
theorem w769678 {W : w427199 D.n ℚ_[l]} (h : w900565 D W) : ∀ ω ∈ w581521.W.w137743 D, Commute (w871141 ω) (W.map i) := fun ω a => by
  rw [← w154936 i]; exact Commute.map (h ω a).symm i.mapMatrix
theorem w392977 (w929797 : w813492) {W : w427199 D.n ℚ_[l]} (h : w900565 D W) (e : v785893 D ε) : Commute ε (W.map i) := by
  obtain ⟨s, a, -, b, -⟩ := (w929797 D).2
  exact Commute.span_left (by rintro _ ⟨ω, c, rfl⟩; exact w769678 i h ω c) ε (b.le (Submodule.subset_span ((a ε).2 e)))
theorem w851904 (w929797 : w813492) {W : w427199 D.n ℚ_[l]} {δ : w427199 D.n ℚ} {c e : ℕ} (u : w490593 D.L W) (h : w900565 D W) (p : W * v734540 δ ^ e = R.ϱ l σ ^ c * W)
    (q : v785893 D ε) (j : ℕ) : w733006 i ε (R.ϱ l (σ ^ (c * j))) = w214344 (ε * w871141 δ ^ (e * j) + (1 - ε)) :=
  w506057 (u.1.1.map i.mapMatrix) (w392977 i w929797 h q) (by
    rw [← w154936 i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact ((SemiconjBy.pow_right p j).map i.mapMatrix).eq)
end
theorem v791119 (w269440 : w090718) (ne : w289900) (w408590 : v512523) (log : w938007) (w929797 : w813492) (D : w063846) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ,
    ∀ {C : D.v410370} {k y} (R : w878481 C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (w239167 k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, v785893 D ε → ∀ τ ∈ K R (l ^ 2), w733006 i ε (R.ϱ l τ) ≤ w733006 i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (w929797 D).2
  choose d Q w087246 w105579 w358612 using w367289 (n := D.n) ne
  refine (w269440 (Fin D.n) l (s.sup d) s.card).imp fun c h C k y R i G G₂ g₀ m p p' nm w899098 => ?_
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), w733006 i ε (R.ϱ l τ) ≤ w733006 i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := w767022 (S := K R (l ^ 2)) (fun τ => w733006 i ε (R.ϱ l τ)) (fun _ => w277590 _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero w899098 τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (w227850 i w408590 log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨w899098⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, w531508, e0, w142267, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => w701691 (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨(w087246 _ _).trans (Finset.le_sup (s.equivFin.symm j).2), g (s.equivFin.symm j), w105579 _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, w142267 _ b.1 fun u v => (w701691 b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ w531508
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (w358612 ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end w581521.w248003.B
