import P.M08171
import P.M22063
import P.M62493
import P.M63157
import P.M10160

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w172155
open Matrix w581521.L w581521.E.w590302 Module Filter
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w312257 w550453)
variable {n l p : ℕ} [Fact l.Prime] {L : w148367 n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : w427199 n ℂ} {g g' W : w427199 n ℚ_[l]} {U : w508236 n}
  {a b : w295602 n ℚ_[l]} {𝔰 w361065 w626516 : w579530 n ℂ}

theorem w433707 (x : w295602 n ℚ) : κ ∘ w827376 x = v337716 (w729349 x) := funext fun i => (map_ratCast κ _).trans (Complex.ofReal_ratCast _).symm
theorem v225854 (A : w427199 n ℚ_[l]) (x : w295602 n ℚ_[l]) : κ ∘ (A *ᵥ x) = A.map κ *ᵥ (κ ∘ x) := (w101144 κ A x).symm
theorem w152959 (c : ℚ_[l]) (x : w295602 n ℚ_[l]) : κ ∘ (c • x) = κ c • κ ∘ x := funext fun i => map_mul κ _ _
theorem w143956 (x y : w295602 n ℚ_[l]) : κ ∘ (x + y) = κ ∘ x + κ ∘ y := funext fun i => map_add κ _ _
theorem w601897 (x y : w295602 n ℚ_[l]) : κ ∘ (ad L ℚ_[l] x *ᵥ y) = ad L ℂ (κ ∘ x) *ᵥ (κ ∘ y) := (v225854 _ _).trans (congrArg (· *ᵥ _) (w600122 κ x))
theorem w450000 : κ ∘ a = 0 ↔ a = 0 := funext_iff.trans ((forall_congr' fun _ => map_eq_zero κ).trans funext_iff.symm)
theorem w310217 (A : w427199 n ℚ) (x : w295602 n ℚ) : (v734540 A : w427199 n ℚ_[l]) *ᵥ w827376 x = w827376 (A *ᵥ x) := w101144 (Rat.castHom ℚ_[l]) A x
theorem w582676 (x : w295602 n ℚ) : ad L ℚ_[l] (w827376 x) = v734540 (ad L ℚ x) := (w600122 (Rat.castHom ℚ_[l]) x).symm
theorem w449900 {T : Set (w295602 n ℚ_[l])} (S : w579530 n ℂ) (h : ∀ x ∈ T, κ ∘ x ∈ S) (m : a ∈ Submodule.span ℚ_[l] T) : κ ∘ a ∈ S :=
  Submodule.span_induction h ((w450000 (κ := κ)).2 rfl ▸ zero_mem S) (fun x y _ _ u v => w143956 (κ := κ) x y ▸ add_mem u v)
    (fun c x _ u => w152959 (κ := κ) c x ▸ S.smul_mem _ u) m
theorem w063050 (m : a ∈ w076561 l U) : κ ∘ a ∈ v015092 U := w449900 _ (by rintro _ ⟨x, u, rfl⟩; exact Submodule.subset_span ⟨x, u, (w433707 x).symm⟩) m
theorem w453790 : a ∈ w076561 l U ↔ ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ a ∈ U := E7.w366328
theorem w266660 {x : w295602 n ℚ} (m : x ∈ U) : w827376 x ∈ w076561 l U := Submodule.subset_span ⟨x, m, rfl⟩
theorem w942674 {S : w579530 n ℚ_[l]} (h : ∀ x ∈ U, w827376 x ∈ S) : w076561 l U ≤ S := Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem w111245 {A : w427199 n ℚ} (h : ∀ x ∈ U, A *ᵥ x ∈ U) : v734540 A ∈ w006465 (w076561 l U) :=
  w942674 (S := (w076561 l U).comap (v734540 A).mulVecLin) fun x m => by rw [Submodule.mem_comap, mulVecLin_apply, w310217]; exact w266660 (h x m)
theorem w074426 : finrank ℚ_[l] (w076561 l U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have i : LinearIndependent ℚ_[l] fun j => algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j := linearIndependent_algebraMap_comp_iff.2
    (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [← Fintype.card_fin (finrank ℚ U), ← finrank_span_eq_card i, le_antisymm (w942674 fun x m => ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => show algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j ∈ w076561 l U from w266660 (b j).2))]
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => b.repr ⟨x, m⟩ j, funext fun i => ?_⟩
  have := congrArg (fun y : U => ((y.1 i : ℚ) : ℚ_[l])) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem w488112 (A : w427199 n ℤ) : ‖(v734540 (w277309 A) : w427199 n ℚ_[l])‖ ≤ 1 := (w968726 zero_le_one).2 fun i j => by
  simpa [v734540, w277309] using Padic.norm_int_le_one (A i j)
theorem w910721 {N M : ℕ} (h : N ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)
theorem w726870 {j M : ℕ} (h : l ^ j ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by simpa using w910721 (l := l) h
theorem w596272 (h : w490593 L g) : ‖g‖ ≤ 1 ∧ ‖g⁻¹‖ ≤ 1 := ⟨(w791763 zero_le_one).1 h.2.1, (w791763 zero_le_one).1 h.2.2⟩
theorem w520097 (h : w490593 L g) : w490593 L g⁻¹ := w815327.2 ⟨w954675.v308409 h.1.2 (w615437 h.1.1).1, (w596272 h).2, g, (w615437 h.1.1).2, (w596272 h).1⟩
theorem w459576 (h : w490593 L g) (h' : w490593 L g') : w490593 L (g * g') := w815327.2 ⟨w954675.mul h.1.2 h'.1.2, (w110838 (w596272 h).1 _).trans (w596272 h').1,
  g'⁻¹ * g⁻¹, by rw [mul_assoc, ← mul_assoc g', (w615437 h'.1.1).1, one_mul, (w615437 h.1.1).1], (w110838 (w596272 h').2 _).trans (w596272 h).2⟩
variable (κ e) in
def w244176 : Subalgebra ℚ_[l] (w427199 n ℚ_[l]) where
  carrier := {A | Commute (κ.mapMatrix A) e}
  mul_mem' u v := by show Commute _ e; rw [map_mul]; exact Commute.mul_left u v
  add_mem' u v := by show Commute _ e; rw [map_add]; exact Commute.add_left u v
  algebraMap_mem' c := by
    show Commute _ e
    rw [show κ.mapMatrix (algebraMap _ (w427199 n ℚ_[l]) c) = algebraMap _ _ (κ c) from diagonal_map (map_zero κ)]
    exact Algebra.commutes _ _
variable (L κ e) in
def w161820 (g : w427199 n ℚ_[l]) : Prop := w490593 L g ∧ g ∈ w244176 κ e
theorem w161820.w877789 (h : w161820 L κ e g) : w939421 L e (g.map κ) := w374937 (h.1.1.1.map κ.mapMatrix) h.2 (w473014 κ h.1.1.2)
theorem w161820.mul (h : w161820 L κ e g) (h' : w161820 L κ e g') : w161820 L κ e (g * g') := ⟨w459576 h.1 h'.1, mul_mem h.2 h'.2⟩
theorem w769529 (h : IsUnit g) : g⁻¹.map κ = (g.map κ)⁻¹ :=
  (inv_eq_right_inv ((map_mul κ.mapMatrix _ _).symm.trans ((congrArg _ (w615437 h).1).trans (map_one _)))).symm
theorem w161820.v308409 (h : w161820 L κ e g) : w161820 L κ e g⁻¹ := ⟨w520097 h.1, show Commute (g⁻¹.map κ) e from w769529 (κ := κ) h.1.1.1 ▸ (w336408 h.w877789).2.1⟩
theorem w161820.w857745 (w408590 : v512523) (h : w161820 L κ e g) (h' : w161820 L κ e g') (d : ‖g - g'‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : (g * g'⁻¹).map κ ∈ w300119 L e :=
  Submonoid.subset_closure ⟨(h.mul h'.v308409).w877789, (w408590 n).1 l κ _ ((w791763 (by positivity)).2 (by
    rw [← (w615437 h'.1.1.1).1, ← sub_mul]; exact (w962180 (w596272 h'.1).2 _).trans d))⟩
theorem w615930 {V : w579530 n ℚ_[l]} (h : w403459 L V g) (c : ∀ b ∈ V, ad L ℚ_[l] b ∈ w244176 κ e) : w161820 L κ e g :=
  let ⟨v, p, q, r⟩ := A.w150580 h
  ⟨w815327.2 ⟨h.1, q, v, p, r⟩, by simpa using add_mem (show _ ∈ w244176 κ e from NonUnitalAlgebra.adjoin_le
    (S := (w244176 κ e).toNonUnitalSubalgebra) (Set.image_subset_iff.2 c) h.2.2) (one_mem _)⟩
theorem w043570 (pp : p.Prime) (w042049 : 3 < p) {N : ℕ} (h : ¬ p ∣ N) : v080436 p (3 * N) :=
  ⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero p)), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three pp).2 w042049.ne) (pp.coprime_iff_not_dvd.2 h).symm⟩
theorem w344757 {w : ℕ → w473129 n} (h : w119390 p w W) (pp : p.Prime) (w042049 : 3 < p) (ne : l ≠ p) (S : Subalgebra ℚ_[l] (w427199 n ℚ_[l]))
    (k : ∀ M, v080436 p M → v734540 (w277309 (w M).1) ∈ S) : W ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨j, hj⟩ := (v952861 (l := l) 1 e).exists
    have lv := w043570 pp w042049 fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    exact ⟨_, k _ lv, (dist_eq_norm _ _).trans_lt ((((w791763 (norm_nonneg _)).1 (h _ lv)).trans (w726870 (dvd_mul_left _ _))).trans_lt
      (by rwa [mul_one] at hj))⟩)
theorem w555416 {v : v921748 l} {τ : w509195} (d : v.v821721 τ) (c : w661643 L e 𝔰) (c₂ : w661643 L e w626516) (k : w939421 L e g₀) (m : w880135 L e 𝔰 w361065 τ ω g₀)
    (h : w161820 L v.κ e g) (le : w626516 ≤ w361065.map (g.map v.κ).mulVecLin) : w880135 L e 𝔰 w626516 τ ω (g.map v.κ * g₀) :=
  ⟨w692325 c c₂ (w296455 h.w877789 k) (by rwa [map_mul', m.1]), fun ν u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← m.2 ν u]
    exact funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_sum, map_mul, map_apply, show ∀ a, τ (v.κ a) = v.κ a from d]⟩
theorem w414286 {S : w579530 n ℂ} (h : ∀ x ∈ U, e *ᵥ v337716 (w729349 x) ∈ S) : w368920 e U ≤ S :=
  Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.image_subset_iff.2 h))
theorem w276812 (h : w435135 L g a) (f : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := by
  obtain ⟨m, -, t⟩ := h
  have k : ∀ j : ℕ, g ^ j *ᵥ b = b := fun j => j.rec (by simp) fun j i => by rw [pow_succ, ← mulVec_mulVec, f, i]
  exact tendsto_nhds_unique (((A.w662347 b).tendsto _).comp t) (tendsto_const_nhds.congr fun j => by
    simp only [Function.comp, smul_mulVec, sub_mulVec, k, one_mulVec, sub_self, smul_zero])
variable {D : w063846} {𝔱 V : w508236 D.n} {N d E : ℕ} {z t : w295602 D.n ℤ} {f : Polynomial ℤ} {C : D.v410370} {k : w870640} {y x : w295602 D.n ℝ}
theorem w227655 (h : w255866 D 𝔱 N z f d) : w595371 D.L (w827376 (w684624 z)) = w076561 l 𝔱 := le_antisymm (fun b m => w453790.2 fun φ => (h.ker _).1.2
  ((E7.w783970 φ _ b).symm.trans ((congrArg (φ ∘ ·) ((congrArg (· *ᵥ b) (w582676 _)).symm.trans m)).trans (funext fun _ => map_zero φ))))
  (w942674 fun x m => A.w458773.2 (by rw [w582676, w310217, (h.ker x).1.1 m]; exact funext fun _ => Rat.cast_zero))
variable {v : w793557 p} {w : ℕ → w473129 D.n} {δ₀ : w427199 D.n ℚ} {e : w427199 D.n ℂ}
theorem tor (ta : w878625) (D : w063846) : ∃ c, ∀ {C : D.v410370} {y V t p} {v : w793557 p} {E x w 𝔱 δ₀}, w346609 C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ v657442 D V ⊔ D.w481399 V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ w255866 D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => w860166.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem v807956 (w265582 : w413910) (st : w775030) (w902116 : w802107) (R : w878481 C k y) {σ : w239167 k} (G : w997872 D y V t N) (w093127 : w202300 D (v657442 D V)) (F : w107230 D V e)
    (s : v.σ = σ) (h : w346609 C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, w119390 p w W ∧ w161820 D.L κ e W ∧
      W ∈ w006465 (w076561 l (v657442 D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ w827376 a = W *ᵥ w827376 a) ∧ ∀ M, v080436 p M → w161820 D.L κ e (v734540 (w277309 (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - v734540 (w277309 (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨w042049, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, w247127, w187560, -, -, w850106⟩ := w265582 D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ w042049 (s ▸ m) k l ne
  have hm := fun M q => ((w229411 D 3).2 _ (((w229411 D 3).1 _).1 (k.w555095 M q).1).1).2.2.1
  have h1 : ∀ M, v080436 p M → ∀ a ∈ v657442 D V, w277309 (w M).1 *ᵥ a ∈ v657442 D V := fun M q => by
    rw [← ((w902116 D).choose_spec y V t N G w093127).2.2.1]
    refine (Submodule.span_le (p := (D.w107538 _).comap (w277309 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, w954675.w059037 (hm M q) a b⟩
  have h2 : ∀ M, v080436 p M → w161820 D.L κ e (v734540 (w277309 (w M).1)) := fun M q => ⟨w815327.2 ⟨w473014 (Rat.castHom ℚ_[l]) (hm M q), w488112 _, _,
    (map_mul (v083616 ℚ_[l]) _ _).symm.trans ((congrArg _ (w619373 (w M)).1).trans (map_one _)), w488112 _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.w154936]; exact ((st D V y G.w336717.1.1).2.2 e F).2.2.2.2.2 _ (k.w555095 M q).1 (h1 M q)⟩
  exact ⟨W, w247127, ⟨w187560, w344757 w247127 v.hp.1 w042049 ne _ fun M q => (h2 M q).2⟩, w344757 w247127 v.hp.1 w042049 ne _ fun M q => w111245 (h1 M q), w850106,
    fun M q => ⟨h2 M q, fun d => ((w791763 (norm_nonneg _)).1 (w247127 M q)).trans (w726870 d)⟩⟩
theorem fin (w083718 : w970650) {𝔰 w231979 : w579530 D.n ℂ} {K : w870640} {a a' : w427199 D.n ℂ} {s : Finset (w427199 D.n ℂ)} (w942729 : w943200 D.L e) (c : w661643 D.L e 𝔰)
    (w511153 : ∀ ω ∈ w247045 D.L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) (h : ∀ ω ∈ s, w939421 D.L e a ∧ w939421 D.L e a' ∧ ∃ τ ∈ w239167 K, ∃ g ∈ w300119 D.L e,
      w880135 D.L e 𝔰 w231979 τ ω (a' * g * a)) : w890150 D.L e w231979 K :=
  let ⟨_, m, _⟩ := w511153 1 (one_mem (w115832 D.L e 𝔰))
  (w083718 _).elim fun _ j => j _ e 𝔰 (w084195 D.mem) w942729 c w231979 K a a' (h _ m).1 (h _ m).2.1 fun ω u =>
    let ⟨ω', p, q⟩ := w511153 ω u; let ⟨τ, r, g, t, u⟩ := (h ω' p).2.2
    ⟨τ, r, g, t, u.1, fun ν i => (u.2 ν i).trans (by rw [q ν i.1])⟩
end w581521.w248003.w172155
