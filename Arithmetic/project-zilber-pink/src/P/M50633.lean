import P.M64508
import P.M56391

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.E
open Pointwise
theorem w449461 (n l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ (n * n), w399838.w693945.w890140 n l c := ⟨l ^ (n * n), le_rfl, fun G _ ϱ ξ G₂ s hN ⟨g₀, h₀, n₀⟩ => by
  obtain ⟨A, eA⟩ : ∃ A, A = Submodule.span ℤ_[l] (ϱ '' G₂) := ⟨_, rfl⟩
  have w129223 : ∀ g ∈ G₂, ϱ g ∈ A := fun g h => eA ▸ Submodule.subset_span ⟨g, h, rfl⟩
  have ind : ∀ (W : Type) [AddCommGroup W] [Module ℤ_[l] W] (f : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] W)
      (B : Submodule ℤ_[l] W), (∀ g ∈ G₂, f (ϱ g) ∈ B) → ∀ a ∈ A, f a ∈ B := fun W _ _ f B h a ha =>
    (Submodule.span_le (p := B.comap f)).2 (by rintro _ ⟨g, b, rfl⟩; exact h g b) (eA ▸ ha)
  have w636913 : ∀ g ∈ G₂, ∀ a ∈ A, ϱ g * a ∈ A := fun g h => ind _ (LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by
    simpa using w129223 _ (G₂.mul_mem h h')
  have w929975 : ∀ g, ∀ a ∈ A, ϱ g * a * ϱ g⁻¹ ∈ A := fun g =>
    ind _ (LinearMap.mulRight _ (ϱ g⁻¹) ∘ₗ LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by simpa using w129223 _ (hN.conj_mem _ h' g)
  have q : ∀ g ∈ G₂, ∀ g', ∀ a ∈ A, ϱ g' = ϱ g + (l : ℤ_[l]) • a → ∃ a ∈ A, ϱ (g⁻¹ * g') = 1 + (l : ℤ_[l]) • a :=
    fun g h g' a ha e => ⟨_, w636913 _ (G₂.inv_mem h) a ha, by rw [map_mul, e, mul_add, ← map_mul, inv_mul_cancel, map_one,
      Matrix.mul_smul]⟩
  let N : Subgroup G :=
    { carrier := {g | g ∈ G₂ ∧ ∃ a ∈ A, ϱ g = 1 + (l : ℤ_[l]) • a}
      mul_mem' := fun {g g'} ⟨h, a, ha, e⟩ ⟨h', a', ha', e'⟩ => ⟨G₂.mul_mem h h', a + ϱ g * a', add_mem ha (w636913 g h a' ha'), by
        rw [map_mul, e', mul_add, mul_one, Matrix.mul_smul, smul_add, ← add_assoc, ← e]⟩
      one_mem' := ⟨G₂.one_mem, 0, zero_mem _, by simp⟩
      inv_mem' := fun {g} ⟨h, a, ha, e⟩ => ⟨G₂.inv_mem h, by simpa using q g h 1 (-a) (neg_mem ha) (by simp [e])⟩ }
  obtain ⟨_, ⟨g₁, h₁, rfl⟩, w544947⟩ := wellFounded_dvdNotUnit.has_min ((fun g => ξ (ϱ (s * g))) '' G₂) ⟨_, g₀, h₀, rfl⟩
  have w269440 : ∀ g ∈ G₂, ξ (ϱ (s * g₁)) ∣ ξ (ϱ (s * g)) := fun g h => by_contra fun c => w544947 _ ⟨g, h, rfl⟩
    (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left c) c)
  obtain ⟨k, hk⟩ := (Ideal.span {(l : ℤ_[l])}).exists_pow_inf_eq_pow_smul A
  have : Module.Finite ℤ_[l] A := Module.Finite.iff_fg.2 (IsNoetherian.noetherian A)
  let b := Module.finBasis ℤ_[l] A
  have inj : Function.Injective fun (x : G₂ ⧸ N.subgroupOf G₂) i => PadicInt.toZMod (b.repr ⟨_, w129223 _ x.out.2⟩ i) :=
    fun x y e => by
      have : ∀ i, (l : ℤ_[l]) ∣ b.repr (⟨_, w129223 _ y.out.2⟩ - ⟨_, w129223 _ x.out.2⟩) i := fun i => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
          map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero]
        exact (congrFun e i).symm
      choose t ht using this
      have e2 : (⟨_, w129223 _ y.out.2⟩ - ⟨_, w129223 _ x.out.2⟩ : A) = (l : ℤ_[l]) • b.equivFun.symm t :=
        b.equivFun.injective (funext fun i => by rw [map_smul, LinearEquiv.apply_symm_apply]; exact ht i)
      rw [← x.out_eq, ← y.out_eq]
      exact QuotientGroup.eq.2 ⟨(x.out⁻¹ * y.out).2, q _ x.out.2 _ _ (b.equivFun.symm t).2
        (eq_add_of_sub_eq' (congrArg Subtype.val e2))⟩
  have fin := Finite.of_injective _ inj
  refine ⟨g₁, h₁, N, k + 1, ⟨fun g ⟨h, a, ha, e⟩ g' => ⟨hN.conj_mem g h g', _, w929975 g' a ha, ?_⟩⟩, fun _ h => h.1,
    Nat.card_pos.ne', (Nat.card_le_card_of_injective _ inj).trans ?_, fun g h d => ⟨h, ?_⟩, fun g ⟨_, a, ha, e⟩ => ?_⟩
  · rw [map_mul, map_mul, e, mul_add, add_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_smul, Matrix.smul_mul]
  · rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (A.finrank_le.trans (by simp [Module.finrank_matrix]))
  · choose y hy using d
    have m := (hk (k + 1) k.le_succ).le ⟨show ϱ g - 1 ∈ _ from (show ϱ g - 1 = (l : ℤ_[l]) ^ (k + 1) • Matrix.of y from
      Matrix.ext hy) ▸ Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial,
      sub_mem (w129223 g h) (map_one ϱ ▸ w129223 1 G₂.one_mem)⟩
    rw [Nat.add_sub_cancel_left, pow_one, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at m
    obtain ⟨a, ha, e⟩ := m
    exact ⟨a, ha.2, eq_add_of_sub_eq' e.symm⟩
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (ind _ (ξ ∘ₗ LinearMap.mulLeft _ (ϱ s)) (Ideal.span {ξ (ϱ (s * g₁))})
      (fun g h => Ideal.mem_span_singleton.2 (by simpa using w269440 g h)) _ (w636913 g₁ h₁ a ha))
    replace ht : ξ (ϱ (s * g₁) * a) = ξ (ϱ (s * g₁)) * t := by rw [← ht, ϱ.map_mul, mul_assoc]; rfl
    rw [ϱ.map_mul (s * g₁), e, mul_add, mul_one, Matrix.mul_smul, map_add, map_smul, ht, smul_eq_mul, mul_left_comm, ← mul_one_add]
    refine mul_ne_zero (ne_zero_of_dvd_ne_zero n₀ (w269440 g₀ h₀)) fun z => (PadicInt.prime_p (p := l)).not_dvd_one ⟨-t, ?_⟩
    linear_combination z⟩
end w581521.E
namespace w581521.w248003
open Matrix NumberField Module
open L (w954675)
open w692049 (w793557 w277309 w962158 v080436 v155653)
open E (w870640 w767836 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w943200 v071449 w288919)
theorem w705199 (hN : v512523) (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) :
    ∃ c ≤ l ^ ((Fintype.card κ + 1) ^ (s * d) * (Fintype.card κ + 1) ^ (s * d)), w399838.w693945.w419452 κ l d s c := by
  have w690640 : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m → g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m} :=
    fun n l _ i g hg hu m hm => (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm
  obtain ⟨c, hb, hc⟩ := E.w449461 (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, by simpa using hb, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have w563615 : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have w221587 : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have w678936 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) w563615
  have w023342 : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans w678936) (w872359 a b))
  let w446137 : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, w023342 g a b⟩ : ℤ_[l])
  have w019127 : ∀ g, (w446137 g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let w738791 : G →* Matrix κ κ ℤ_[l] :=
    { toFun := w446137
      map_one' := hinj (by
        show (w446137 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [w019127, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (w446137 (g * h)).map _ = (w446137 g * w446137 h).map _
        rw [w019127, map_mul, Matrix.map_mul, w019127, w019127]) }
  have w512847 : ∀ g, (w738791 g).map PadicInt.Coe.ringHom = ϱ g := w019127
  let w457498 : G →* _ := (w233473 κ (s * d) ℤ_[l]).comp w738791
  let w755656 : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp w457498
  have w413192 : ∀ g, (w457498 g).map PadicInt.Coe.ringHom = w233473 κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (w233473 κ (s * d) ℤ_[l] (w738791 g)).map _ = _
    rw [w921382, w512847]
  have w770969 : ∀ g, w755656 g = (w233473 κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (w457498 g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← w413192, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → w755656 g ∈ Algebra.adjoin ℂ {w755656 g ^ m} := by
    intro g m hm
    rw [w770969]
    refine w690640 _ l i _ (w770579 _ (by positivity) w678936 (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((w233473 κ (s * d) ℚ_[l]).comp ϱ)
  have w715335 : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = w987978 W (w755656 g) := by
    intro P hP
    obtain ⟨w, hw⟩ := w148839 (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [w770969, w921382]
    refine h1.trans ?_
    simp only [w987978]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [w233473]
  have w795580 : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have w920414 : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, w143720⟩ := w715335 _ (w795580 S)
      have hFg : w987978 WF (w755656 g) ≠ 0 := by
        rw [← w143720, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, w360284, -, -, w579747⟩ := w002755 hc w457498 i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have w451192 : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at w360284
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨w011635, w447747⟩ := w715335 (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, w987978 w011635 (w755656 (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := w131717 w755656 hadj w011635 N w451192 (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← w447747] at this
        exact hg' this
      obtain ⟨h, hh, w713276⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | w335656
      · rwa [w447747]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [w143720]
          exact w579747 h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' w335656
  obtain ⟨w648733, hgs⟩ := w920414 Finset.univ
  obtain ⟨WF, w143720⟩ := w715335 _ (w795580 Finset.univ)
  haveI := hG₂
  have w742603 : ∃ h₀ ∈ G₂, w987978 WF (w755656 (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := w131717 w755656 hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * w648733)
    rw [mul_inv_cancel_left, ← w143720, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, w911673⟩ := w002755 hc w457498 i WF G₂ g₀ hG₂ w742603
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg w740289
    apply h5 g hg
    intro P Q'
    have w752278 := w770579 (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) w563615)
      (ϱ g) (fun a b => (w740289 a b).le) P Q'
    have hcoe : (((w457498 g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (w233473 κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← w413192]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((w457498 g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact w752278
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [w143720]
      exact w911673 g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)
end w581521.w248003
namespace w581521.w248003.B
open Matrix NumberField Module L w608183.w123324
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 w767836 v734540 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w972854)
open w926680 (w871141)
open MvPolynomial (eval)
theorem w834700 {c : ℕ} (h : w399838.w693945.w024799 c) (w378702 : w621504) : ∀ (k : w870640) [FiniteDimensional ℚ k] (A : Subgroup (w239167 k)) (τ : w239167 k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → v522024 A → w581013 r (w239167 k) → w733712 r A → ∃ (p : ℕ) (v : w793557 p), ∃ g ∈ A, w293723.w686899 v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := fun k _ A τ r n w575353 ⟨k', _, o⟩ u u' => by
  have := w086941 k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (w239167 k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, w455086 le_sup_left m⟩, o _ (w455086 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) w575353
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (w378702 k).1] using f⟩
theorem w248670 (ne : w399838.w693945.w529003) (w408590 : v512523) (log : w938007) (w929797 : w813492) (D : w063846) (l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ ((D.n + 1) ^ (D.n * (2 * D.n ^ 2)) * (D.n + 1) ^ (D.n * (2 * D.n ^ 2))),
    ∀ {C : D.v410370} {k y} (R : w878481 C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (w239167 k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, v785893 D ε → ∀ τ ∈ K R (l ^ 2), w733006 i ε (R.ϱ l τ) ≤ w733006 i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (w929797 D).2
  choose Q w087246 w105579 w358612 using fun ε g => ne D.n ε g
  obtain ⟨c, hc, h⟩ := w705199 w408590 (Fin D.n) l (2 * D.n ^ 2) s.card
  refine ⟨c, hc.trans (by
    rw [Fintype.card_fin]; have := (Fact.out : l.Prime).pos; have := w399838.w693945.w521887 a; gcongr <;> omega), fun {C k y} R i G G₂ g₀ m p p' nm w899098 => ?_⟩
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), w733006 i ε (R.ϱ l τ) ≤ w733006 i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := w767022 (S := K R (l ^ 2)) (fun τ => w733006 i ε (R.ϱ l τ)) (fun _ => w277590 _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero w899098 τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (w227850 i w408590 log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨w899098⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, w531508, e0, w142267, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => w701691 (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨w087246 _ _, g (s.equivFin.symm j), w105579 _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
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
namespace w581521.w248003.B
open Matrix NumberField Module L w608183.w123324
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 w767836 v734540 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w972854)
open w926680 (w871141)
variable {S : w911996}
theorem w194392 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {D : w063846} (x : ∃ c ≤ w608293, ∃ n ≤ w608293, w399838.w693945.w020244 S D c n) : ∃ c ≤ w399838.A 9 w608293, ∀ {y k η} (R : w878481 (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).w231743 k y →
    (S.C D).v489348 k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, w733712 r (K R (N ^ j)) := by
  obtain ⟨c, _, n, _, h⟩ := x
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun {y k η} R N X a b w314287 p q => ?_⟩
  obtain ⟨r, w575353, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (w606698 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos w575353 o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (w494461 (pow_pos w314287 j) m).2 (h _ q O σ γ (pow_pos w314287 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, w314287.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (w183225.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine w407332 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (w541109 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd w314287 N.prod_primeFactors_dvd) _)
theorem w740368 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {a a' n n' b b' c : ℕ} (_ : a ≤ w399838.A 9 w608293) (_ : a' ≤ w399838.A 9 w608293) (_ : n ≤ w399838.A 9 w608293) (_ : n' ≤ w399838.A 9 w608293)
    (_ : b ≤ w399838.A 9 w608293) (_ : b' ≤ w399838.A 9 w608293) (_ : c ≤ w608293) : ∃ e ≤ w399838.A 29 w608293, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => w541109 (w407332 x (w407332 x (w380233 x (I.trans (w380233 x (w693794 x a') (w380233 x (w693794 x a)
    (w380233 x (w541109 N n) (w541109 N n'))))) d) (w407332 x s (w407332 x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem w000283 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w102136 : ∃ c ≤ w608293, w399838.w693945.w024799 c) (w378702 : w621504) (ne : w399838.w693945.w529003) (w408590 : v512523) (log : w938007) (w929797 : w813492) {D D' : w063846}
    (hn : D.n ≤ w608293) (hn' : D'.n ≤ w608293) (s : ∃ c ≤ w608293, ∃ n ≤ w608293, w399838.w693945.w020244 S D c n) (s' : ∃ c ≤ w608293, ∃ n ≤ w608293, w399838.w693945.w020244 S D' c n) :
    ∃ c ≤ w399838.A 29 w608293, w399838.w693945.w394579 S D D' c := by
  obtain ⟨a, ha, st⟩ := w248670 ne w408590 log w929797 D 3
  obtain ⟨a', ha', st'⟩ := w248670 ne w408590 log w929797 D' 3
  obtain ⟨b, hb, w517237⟩ := w194392 w774495 s
  obtain ⟨b', hb', w277163⟩ := w194392 w774495 s'
  obtain ⟨c, hc, pl⟩ := w102136
  replace pl := w834700 pl w378702
  obtain ⟨e, he, h⟩ := w740368 w774495 (n := D.n ^ 2) (n' := D'.n ^ 2) (ha.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)) (ha'.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495) hb hb' hc
  refine ⟨e, he, fun y y' k η R R' i N r g₀ h1 h2 h3 h4 w314287 w575353 u m m' => ?_⟩
  have := h1.2.1
  have w512593 := h2.1
  have w702372 := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast w314287
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have w862646 : 3 ≤ X := by linarith
  have w809400 : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact w380233 (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := w517237 R _ X h1 h2 M0 (by linarith) w809400
  obtain ⟨t', w823203, w748634, w874698⟩ := w277163 R' _ X h3 h4 M0 (by linarith) w809400
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (w755441 (dvd_mul_right _ _)) (w755441 (dvd_mul_right _ _))
  have op := fun j => (w642305 R (pow_pos M0 j)).v467638 (w642305 R' (pow_pos M0 j))
  have w396367 : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, w560602, w531508, w142267⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (w957964 R M0).1 (w957964 R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (w755441 (dvd_pow_self _ (by omega))) (w755441 (dvd_pow_self _ (by omega)))) (inf_le_left.trans (w755441 (w396367 _ _ (by omega))))) w531508
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, w747348, B, w583709, j', w462446, w810668, w623347, w355749⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).v498322 w378702)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (w755441 (w396367 j' _ (by omega))))).trans w623347
  obtain ⟨p, v, g, c1, c2, w915672, w905775, w383179⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (w462446 _ (mul_mem m1 (le (a2 w747348)))) (by positivity)
    ((op _).mono s2) (w435785 u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      w874698 _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have w066881 := mul_mem w747348 (w583709 c1)
  have w894543 := mul_mem m1 (le (a2 w066881))
  have w258653 : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 w066881)
  rw [← mul_assoc] at w894543
  refine ⟨p, v, _, c2, w905775, mt (·.mul_right _) w915672, ⟨w894543.1, mul_assoc _ g₂ g ▸ w142267 _ w066881⟩, ⟨w894543.2, w355749 g c1⟩,
    w873735.2 (w755441 (dvd_mul_left _ _) w258653.1), w873735.2 (w755441 (dvd_mul_left _ _) w258653.2), w383179.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) w809400 (by linarith) t1 w748634 ?_
  exact_mod_cast w810668.trans (Nat.mul_le_mul_left _ (w560602.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (w957964 R M0).2 (w957964 R' M0).2)))))
end w581521.w248003.B
namespace w581521.w248003.B
open Matrix NumberField Module L w608183.w123324
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 w767836 v734540 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w972854)
open w926680 (w871141)
open Filter Topology
variable {S : w911996}
theorem w128960 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w485162 : F.w814132) (w382937 : w447129) (w408590 : v512523) (log : w938007) (w929797 : w813492) (w665164 : w413910) (w481204 : w775030) (w646542 : w463601)
    (w479862 : Ext S → w784099 S) (x : Ext S) (rk : w275183 S) {D U₀} (s : Top.w488272 D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (w641148 : ∀ y ∈ D.X, y ∈ w398963 U₀ → w306800.w943200 D r₀ y) {c c' ζ} (_ : c' ≤ w608293) (w265582 : w399838.w693945.w134802 S D r₀ c c' ζ) (w113447 : ∃ c ≤ w608293, w399838.w693945.w131672 S D c)
    (id : ∃ c ≤ w608293, w399838.w693945.w742290 D c) : ∃ c ≤ w399838.A 12 w608293, w399838.w693945.w288116 S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, w265582⟩ := w265582
  obtain ⟨c₁, _, w113447⟩ := w113447
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, w575353, r1, w113447⟩ := w113447 y k η hi hh
  have w838305 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i w583709 w810668 w462446 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (w407332 w838305 r1 ((Real.log_le_self (by positivity)).trans (w693794 w838305 _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have w042049 := w090264 w w462446 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, w265582, -, ce, -⟩ := w265582 p w y γ w583709 (w641148 y hi.1 hy) ((w494461 (R := R) (by omega) mk).1 m) (by omega)
    (w810668 ▸ w183225.1 σ.2 _ hz) (w113447 p w (mt (·.mul_right _) w462446) (w810668 ▸ w183225.1 σ.2)) (w810668 ▸ mk)
  obtain ⟨θ, e1, e2, w694113, ⟨N, n1, j, w570428⟩, N', w074350, w809400, w888237⟩ := ce x.ar.1
  obtain ⟨w085608, -, d1, d2, ⟨_, -, d3⟩, -⟩ := w265582.frob
  have w001209 : w343542 δ *ᵥ z = z := w934931 (W := (w343542 δ).mulVecLin.eqLocus .id).2 (fun a h => (w506176 δ a).trans (congrArg w729349 (d2 a h))) w265582.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z w265582.tor.1.1 θ N N' (p ^ j) w694113.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (w437417 (Rat.castHom ℝ) e1) ((w883293 (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) w001209)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((w929797 D).1 𝔱 δ (Submodule.ext fun b =>
      w860166.trans (w265582.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) w570428 w809400 w888237
  have t := w665164 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk w265582
  obtain ⟨W', -, w392929, w705478, w231367, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o w553964 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast w541109 (w407332 p2 (w407332 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast w074350))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, w247127, w187560, w850106, -⟩ := t l o
  have u := w247127.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {w871141 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, w112488, rfl⟩ := w353201 log w553964 (mul_pos c0 w085608)
    rw [← w600122, w758509]
    refine w449865 ?_ _ (w437417 v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (w488808 R l _)).2 a w112488).1 q))
    rintro _ rfl
    refine ⟨w871141 δ ^ f, pow_mem (w437417 (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← w154936 v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map w850106 v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => w646542 D U y _ (w481204 D U y ex.1).1 (w426852.2 (Submodule.span_mono (Set.image_mono (w173502 w485162 ex.1 ex.2.1))
    (w426852.1 (w344644.2 (w684524 (v959090 (v104270 R mk) (x.w265582.2.2.2.2.1 D σ y γ _ mk (w958473 hi.1)) v.κ) (w600122 v.κ a ▸ w437417 v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (w488808 R l σ)).2 a w553964).1)))))) (w902460 (sep.map (f := Rat.castHom ℂ)) ((w149089 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (w147135 w382937 log w929797 v e (fun τ => w479862 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) w553964 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := w449865 (W := W.map v.κ) (𝒜 := v784864 D (w871141 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (w769678 v.κ w187560 ω h).symm⟩]) π m
    have := (w779333.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (w247127.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (w247127.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w247127.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (w957964 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 w085608) o
  rw [← pow_mul] at h
  rw [← w227850 i w408590 log (show σ ∈ K R (3 ^ 2) from top.1) e o', w851904 i w929797 w392929 w705478 w231367 e, ← w851904 v.κ w929797 w247127 w187560 w850106 e]
  obtain ⟨a', q, q0, w112488, e'⟩ := w353201 log w553964 o'
  refine w444657 D.mem (w600122 v.κ a ▸ w437417 v.κ (Algebra.adjoin_le ?_ (w289356 log h w112488))) (w883293 _ (w488808 R l _).1.2)
    ((w488808 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', w758509]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end w581521.w248003.B
