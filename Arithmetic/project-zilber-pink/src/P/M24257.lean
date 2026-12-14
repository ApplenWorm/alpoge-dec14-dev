import P.M99085
import P.M13821
import P.M34072

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754 w581521.w234091 MvPolynomial
open w810138 (w478944)
open w810138.F (w047238 v089376)
open w581521.w964983 (v930430)

section
variable {ι : Type} {x y z : ι → ℂ} {d : ℕ} {σ : ℂ ≃+* ℂ}
theorem w203803 (h : w478944 x y) : w478944 y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem w864450 (h : w478944 x y) (h' : w478944 y z) : w478944 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem w096910 (x0 : x ≠ 0) (w253539 : y ≠ 0) (h : ∀ i j, x i * y j = x j * y i) : w478944 x y := by
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  have e : y = (y i / x i) • x := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_comm, ← h, mul_div_cancel_left₀ _ a]
  exact ⟨_, fun b => w253539 (by rw [e, b, zero_smul]), e⟩
def w773707 (K : Set ℂ) (d : ℕ) (x : ι → ℂ) : Prop :=
  ∃ Q : Finset (ι → ℂ), Q.card ≤ d ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∃ w ∈ Q, w478944 (fun i => σ (x i)) w
theorem w237743 {s : Set ℂ} (x0 : x ≠ 0) (h : w047238 (Subfield.closure s) d x) : w773707 s d x := by
  classical
  obtain ⟨L, _, l, m⟩ := h
  obtain ⟨j, a⟩ := Function.ne_iff.1 x0
  refine ⟨Finset.univ.image fun (φ : L →ₐ[Subfield.closure s] ℂ) i => φ ⟨_, m j i⟩,
    Finset.card_image_le.trans ((AlgHom.card _ L ℂ).le.trans l), fun σ k => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ
      ⟨σ.toRingHom.comp L.val.toRingHom, fun r =>
        (Subfield.closure_le (t := RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ))).2 k r.2⟩),
      (σ (x j))⁻¹, inv_ne_zero ((map_ne_zero σ).2 a), funext fun i => ?_⟩⟩
  exact (map_div₀ σ _ _).trans (div_eq_inv_mul _ _)
variable [Fintype ι]
theorem w320139 (a2 : w810138.F.w410957) (s : Finset ℂ) (x0 : x ≠ 0) {R : Set (ι → ℂ)} (r : R.Countable)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ w ∈ R, w478944 (fun i => σ (x i)) w) :
    ∃ d, w047238 (Subfield.closure (s : Set ℂ)) d x ∧ (d : ℕ∞) ≤ R.encard := by
  obtain ⟨-, b, c⟩ := a2 (Subfield.closure (s : Set ℂ)) (Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨d, τ, c1, -, c2, w915672⟩ := c ι x x0 fun i j => b _ ((r.image fun w => w j / w i).mono fun _ ⟨σ, k, e⟩ => by
    obtain ⟨_, u, t, t0, rfl⟩ := h σ fun z m => k z (Subfield.subset_closure m)
    exact ⟨_, u, (mul_div_mul_left _ _ t0).trans (e.trans (map_div₀ σ _ _)).symm⟩)
  choose w u k using fun i => h (τ i) fun z m => c1 i z (Subfield.subset_closure m)
  refine ⟨d, c2, ?_⟩
  simpa using encard_le_encard_of_injOn (s := univ) (f := w) (fun i _ => u i)
    fun i _ j _ e => w915672 i j (w864450 (k i) (w203803 (e ▸ k j)))
theorem w350179 (a2 : w810138.F.w410957) {s : Finset ℂ} (x0 : x ≠ 0) (h : w773707 s d x) : w047238 (Subfield.closure (s : Set ℂ)) d x := by
  obtain ⟨Q, q, h⟩ := h
  obtain ⟨e, ⟨L, a, b, c⟩, l⟩ := w320139 a2 s x0 Q.countable_toSet h
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_le] at l
  exact ⟨L, a, b.trans (l.trans q), c⟩
theorem v207764 {T : Type} [Finite T] (H : Submodule ℂ (ι → ℂ)) (w : T → ι → ℂ) (h : ∀ a ∈ H, ∃ t, ∑ i, a i * w t i = 0) :
    ∃ t, ∀ a ∈ H, ∑ i, a i * w t i = 0 :=
  (Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun t => (LinearMap.ker (Fintype.linearCombination ℂ (w t))).comap H.subtype)
    (eq_univ_of_forall fun a => mem_iUnion.2 (h a a.2))).imp fun _ e a u => e.ge (x := ⟨a, u⟩) trivial
end
theorem v302180 {G : Type} [Group G] {Λ H : Subgroup G} (f : (Λ.subgroupOf H).FiniteIndex) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ H) ∧ ∀ γ ∈ H, ∃ t ∈ T, ∃ s ∈ Λ, γ = s * t := by
  refine ⟨(finite_range fun a : H ⧸ Λ.subgroupOf H => a.out⁻¹.1).toFinset, fun t u => ?_, fun γ g => ?_⟩
  · obtain ⟨a, rfl⟩ := (Finite.mem_toFinset _).1 u
    exact a.out⁻¹.2
  · obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf H) ⟨γ, g⟩⁻¹
    exact ⟨_, (Finite.mem_toFinset _).2 ⟨_, congrArg (fun a : H => a⁻¹.1) e⟩, ρ.1.1, ρ.2, by simp⟩
theorem w200442 {n : ℕ} {U : w508236 n} {X H : ℕ} (h : w591806 U X) {γ : w473129 n} (b : ∀ i j, |γ.1 i j| ≤ H) :
    w591806 (U.map (w430843 γ).mulVecLin) (n * (H * X)) := Submodule.map_le_iff_le_comap.2 (w475849.v777704 h fun a m c =>
  Submodule.subset_span ⟨⟨_, m, rfl⟩, γ.1 *ᵥ a, (v286093.w680328 _ a).symm, fun i => w475849.w236842 (b i) c⟩)

variable {D : w063846} {Γ Λ : Subgroup (w473129 D.n)} {ι κ : Type} [Fintype ι] [Fintype κ] {u : w295602 D.n ℝ → ι → ℂ} {k : ℕ}
  {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (v : w579524)
include v
theorem w270377 {γ} (g : γ ∈ D.w499190 1) {y} (m : y ∈ D.X) : D.v804134 (v089970 γ y) = (D.v804134 y).map (w430843 γ).mulVecLin := by
  have := (v.w599009 D D _ _ y ((v.lv D 1).2 γ (v905798 v.lv g)) (w536226 m).1).2.2.2.1
  rwa [v286093.w555126] at this
theorem w627425 (f : w049370 D 3 Λ) (l : ∀ i, w403676 D Λ k fun y => u y i) {y} (m : y ∈ D.X) (H : Submodule ℂ (ι → ℂ))
    (h : ∀ a ∈ H, ∃ γ ∈ D.w499190 3, ∑ i, a i * u (v089970 γ y) i = 0) : ∃ γ ∈ D.w499190 3, ∀ a ∈ H, ∑ i, a i * u (v089970 γ y) i = 0 := by
  obtain ⟨T, t, r⟩ := v302180 f.2
  obtain ⟨γ, e⟩ := v207764 H (fun t : T => u (v089970 t.1 y)) fun a w => by
    obtain ⟨γ, g, e⟩ := h a w
    obtain ⟨β, b, s, c, rfl⟩ := r γ g
    have o := w893910 v.lv (t β b) m
    simp only [w963817, fun i => l i s c _ o, mul_left_comm (a _), ← Finset.mul_sum] at e
    exact ⟨⟨β, b⟩, (mul_eq_zero.1 e).resolve_left (pow_ne_zero _
      (((v.nu D).2 _ le_rfl).w833129 ⟨s, w648609 v.lv (v905798 v.lv (f.1 c))⟩ o))⟩
  exact ⟨_, t _ γ.2, e⟩
variable (w962180 : w876214) (ar : v724242 D.L D.y₀ Γ) (c : w963519 D Γ k u)
include w962180 ar c
theorem w358394 (B : D.Base 3 θ 𝒯) : ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∀ p p', v089376 D.X θ σ p p' →
    ∃ γ ∈ D.w499190 3, w478944 (fun i => σ (u p i)) (u (v089970 γ p')) := by
  classical
  obtain ⟨-, Λ, le, -, f, -⟩ := (v.w899098 D).2 Γ ar
  have l : ∀ i, w403676 D Λ k fun y => u y i := fun i γ g => (c.w457948 i).2 γ (le g)
  obtain ⟨N, h⟩ := w962180 D 3 κ θ 𝒯 three_pos dvd_rfl B Λ k f
  obtain ⟨P, p1, p2⟩ := h ι (fun i y => u y i) fun i => ⟨(c.w457948 i).1, l i⟩
  refine ⟨P.support.biUnion fun m => (P.coeff m).coeffs, fun σ fx p p' ⟨m, m', t, _, e⟩ => ?_⟩
  have q : map (eval (θ p')) P = t ^ N • map σ.toRingHom (map (eval (θ p)) P) := MvPolynomial.ext _ _ fun j => by
    rw [coeff_smul, coeff_map, coeff_map, coeff_map, e, w615984 (p1 j), map_eval,
      show map σ.toRingHom (P.coeff j) = P.coeff j from MvPolynomial.ext _ _ fun i => (coeff_map _ _ _).trans ?_]
    · rfl
    · by_cases z : (P.coeff j).coeff i = 0
      · rw [z, map_zero]
      · exact fx _ (Finset.mem_biUnion.2 ⟨j, mem_support_iff.2 fun o => z (by simp [o]), coeff_mem_coeffs i z⟩)
  obtain ⟨γ, g, o⟩ := w627425 v f l m' (LinearMap.ker (Fintype.linearCombination ℂ fun i => σ (u p i))) fun a w => (p2 a p' m').1 (by
    have := (p2 (fun i => σ.symm (a i)) p m).2 ⟨1, one_mem _, σ.injective (by
      simpa [v834731, Fintype.linearCombination_apply] using w)⟩
    rw [q, smul_eval, show a = σ.toRingHom ∘ fun i => σ.symm (a i) from funext fun i => (σ.apply_symm_apply _).symm,
      ← map_eval, this, map_zero, mul_zero])
  refine ⟨γ, g, w096910 (fun z => c.ne p m (funext fun i => (map_eq_zero σ).1 (congrFun z i))) (c.ne _ (w893910 v.lv g m'))
    fun i j => sub_eq_zero.1 ?_⟩
  have := o (Pi.single j (σ (u p i)) - Pi.single i (σ (u p j))) (by simp [mul_comm])
  simpa only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using this
theorem w183156 (S : w911996) : ∃ s : Finset ℂ, ∀ p ∈ D.X, D.sd p = 0 → ∃ d, w047238 (Subfield.closure (s : Set ℂ)) d (u p) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  obtain ⟨s, h⟩ := w358394 v w962180 ar c B
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (w473129 D.n) := Units.val_injective.countable
  refine ⟨insert ((S.C D).ζ 3) s, fun p m z => (w320139 v.a2 _ (c.ne p m) (((v.w059456 D).1.prod countable_univ).image
    fun q : _ × w473129 D.n => u (v089970 q.2 q.1)) fun σ fx => ?_).imp fun _ => And.left⟩
  obtain ⟨p', a, b⟩ := (v.spec S D).w670872 σ (fx _ (Finset.mem_insert_self _ _)) p m
  obtain ⟨γ, -, o⟩ := h σ (fun z w => fx z (Finset.mem_insert_of_mem w)) p p' a
  rw [(t p m).2.1, (t p' a.2.1).2.1, z] at b
  exact ⟨_, ⟨(p', γ), ⟨((v.w059456 D).2.1 p' a.2.1).2 b, trivial⟩, rfl⟩, o⟩
theorem w670872 (ms : w167898) {S : w911996} (w040329 : w650551 S) (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ D.X, w773707 s d (u p) →
    ∃ γ ∈ Γ, w591806 (D.v804134 (v089970 γ p)) ((d + 2) ^ e) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t0 := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  have a := w043570 v B
  obtain ⟨s₁, h⟩ := w358394 v w962180 ar c B
  obtain ⟨g1, Λ, le, f1, f, -⟩ := (v.w899098 D).2 Γ ar
  obtain ⟨R, r1, r2⟩ := v302180 (Λ := Λ) (H := Γ) ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right g1 z)⟩
  obtain ⟨c₁, k₁, w040329⟩ := v.w182631 _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (w040329 D) (insert ((S.C D).ζ 3) (s ∪ s₁))
  obtain ⟨c₀, PP, c0, re⟩ := v.re D
  choose C w222901 using fun P => w006108.w120055 v.w222901 (D := D) P c0
  obtain ⟨m, ms⟩ := ms D
  obtain ⟨-, T, t1, t2⟩ := ar
  obtain ⟨H, hH⟩ := ((t1.prod finite_univ).image fun q : _ × Fin D.n × Fin D.n => (q.1⁻¹.1 q.2.1 q.2.2).natAbs).bddAbove
  obtain ⟨e, he⟩ := w475849.v024928 (.C D.n * (.C H * (.C (PP.sup C) * (.C c₁ * (.X * .C R.card) ^ k₁) ^ 2 + .C 2) ^ m))
  refine ⟨e, fun d p i ⟨Q, w087246, w105579⟩ => ?_⟩
  obtain ⟨N, n1, w570428⟩ := w040329 (d * R.card) p i (w350179 v.a2 (B.model.ne p i) ⟨(Q ×ˢ R).image fun w =>
    (S.C D).θ 3 (v089970 w.2 (Classical.epsilon fun z => z ∈ D.X ∧ w478944 w.1 (u z))), Finset.card_image_le.trans
      ((Finset.card_product _ _).le.trans (Nat.mul_le_mul_right _ w087246)), fun σ fx => by
    obtain ⟨p', b, -⟩ := (v.spec S D).w670872 σ (fx _ (by simp)) p i
    obtain ⟨γ, g, o⟩ := h σ (fun z w => fx z (by simp [w])) p p' b
    obtain ⟨w, w247127, w187560⟩ := w105579 σ fun z w => fx z (by simp [w])
    have o' := w864450 (w203803 w187560) o
    obtain ⟨w617143, w020316⟩ := Classical.epsilon_spec (p := fun z => z ∈ D.X ∧ w478944 w (u z)) ⟨_, w893910 v.lv g b.2.1, o'⟩
    obtain ⟨β, j, _, rfl, y⟩ := c.sep _ w617143 _ (w893910 v.lv g b.2.1) (w864450 (w203803 w020316) o')
    obtain ⟨t, w630743, l, w367541, rfl⟩ := r2 β j
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product w247127 w630743), w864450 b.2.2
      ((B.sep _ b.2.1 _ (w893910 v.lv (g1 (r1 t w630743)) w617143)).2 ⟨_, mul_mem (inv_mem (f.1 w367541)) g,
        ((w963817 _ _ _).trans ((congrArg (v089970 l⁻¹) (y.trans (w963817 _ _ _))).trans (w303234 _ _))).symm⟩)⟩⟩)
  obtain ⟨δ, g, P, j, r⟩ := re p i
  have o := t0 _ r.1
  have cl := fun S s => ((a.snd v).1 S s).1
  obtain ⟨U, u1, w780697, w991243⟩ := (o.2.2 N).1 ((o.1.2 ⟨(t0 p i).1.1.1, a.v308409 (cl _ (t0 p i).1.1.1) g (t0 p i).1.1.2⟩).antisymm
    ((t0 p i).1.2 ⟨o.1.1.1, (congrArg (· ∈ _) (w303234 δ p)).mp (a.v308409 (cl _ o.1.1.1) (inv_mem g) o.1.1.2)⟩) ▸ w570428)
  obtain ⟨t, w, y⟩ := t2 δ (v905798 v.lv g)
  refine ⟨_, y, ?_⟩
  rw [w963817, w270377 v (by simpa using mul_mem (g1 y) (inv_mem (a.g1 g))) r.1]
  refine w475849.mono (w200442 (H := H) (ms U _ _ u1 w780697.le (w222901 P U _ N r (L.w115923 u1) w991243).1) fun i j =>
    (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 (hH ⟨(t, i, j), ⟨w, trivial⟩, rfl⟩))) (le_trans ?_ (he d))
  have := Finset.le_sup (f := C) j
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  gcongr

end w581521.v405338
