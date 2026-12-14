import P.M44305
import P.M86732
import P.M84990
import P.M72079
import P.M81612
import P.M13995

set_option autoImplicit false
noncomputable section
namespace w175273.w363439
open Matrix Complex w581521 w581521.L w175273.v568754 Set
open w175273.v071449 (w632472 w822690 w775171)
open w399838.B.w529675 (w873598 w297251 w287712)
open v805736.w446365 (w844588 w888555)
open w810138.F (v609327)
variable {n : ℕ} {D : w194980 n} {μ₀ μ : w295602 n ℂ} {Γ Γ' N : Subgroup (w473129 n)} {γ : w473129 n} {k k' a a' b b' δ δ' i R : ℕ} {χ χ' : w295602 n ℚ}
  {f f' : w196953 D μ₀ → ℂ} {B B' : w196953 D μ₀} {V : Set (w295602 n ℂ)}

theorem w487884 {A : Type} {C S : Set A → Prop} {K K' : ℕ → Set A → Prop} {F F' : ℕ → ℕ} (φ ψ : ℕ → ℕ)
    (a : ∀ δ δ' V, φ δ ≤ δ' → K δ V → K' δ' V) (b : ∀ δ V, K' δ V → K (ψ δ) V) (l : ∀ x, x ≤ φ x) (h : w287712 C S K F)
    (m : ∀ δ, φ (F (ψ δ)) ≤ F' δ) : w287712 C S K' F' := fun V v => ⟨(h V v).1.elim fun δ k => ⟨_, a δ _ V le_rfl k⟩, fun δ k =>
  have := (h V v).2 _ (b δ V k)
  ⟨this.1, this.2.1.trans ((l _).trans (m δ)), fun W o => (this.2.2 W o).imp fun Z z => ⟨a _ _ Z (m δ) z.1, z.2⟩⟩⟩
theorem w786348 {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) : w888555 X (w810138.F.w357546 θ) := fun 𝒞 ne cl => by
  obtain ⟨_, ⟨W, w, rfl⟩, m⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
    ((fun W => ⨅ x ∈ W, RingHom.ker (MvPolynomial.eval (θ x))) '' 𝒞) (ne.image _)
  refine ⟨W, w, fun Y y l x u => by_contra fun z => ?_⟩
  obtain ⟨_, ⟨_, P, -, -, rfl⟩, p, q⟩ := (w844588.1 (cl Y y)).2 x ((w844588.1 (cl W w)).1 u) z
  refine m _ ⟨Y, y, rfl⟩ (lt_of_le_not_ge (biInf_mono l) fun e => p ?_)
  exact (e.trans (biInf_le _ u)) (by simpa only [Submodule.mem_iInf, RingHom.mem_ker] using q)
def w999437 : Prop := w139441 fun _ D μ₀ => ∀ Γ, v724242 D μ₀ Γ → w888555 (v202846 D μ₀) (w382262 D μ₀ Γ)
theorem w852706 (mu : w228282.w559053) (w925231 : w006228) (emb : w420961) (grp : w993993) (w095070 : w772392) (aut : w781405) (w603763 : w594480) : w999437 := fun n D μ₀ p Γ a => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := w499190 (w499190 (grp n D μ₀ p g r B 𝔲 e) (w095070 g)) (mu g)
  obtain ⟨⟨⟨Γ₀, gp⟩, w095070⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.w419095.1
  obtain ⟨_, θ, _, bs⟩ := w925231 B.D _ (mul_pos three_pos M0) (dvd_mul_right 3 M)
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a gp.1
  exact fun 𝒞 ne cl => (v738330 aut w603763 p gp.1 b (l.trans inf_le_right) nm).w850618 (fun 𝒞 ne cl => w786348 _ _ 𝒞 ne fun Y y =>
    w095070 r 𝔲 𝒟 (dvd_mul_right 3 M) B _ _ _ bs n D μ₀ e Γ₀ p gp Y (cl Y y)) 𝒞 ne fun Y y =>
      (((v738330 aut w603763 p a b (l.trans inf_le_left) nm).cl Y).1 (cl Y y)).1

def w448691 (a b : ℕ) (χ : w295602 n ℚ) : Prop := ∀ i, (χ i).den ∣ a ∧ |χ i| ≤ b
def w943200 (Γ : Subgroup (w473129 n)) (a b : ℕ) (f : w196953 D μ₀ → ℂ) : Prop :=
  ∃ k ≤ b, ∃ χ, f ∈ Submodule.span ℂ {F | ∃ χ', w232148 D μ₀ Γ k χ' F ∧ w822690 D χ' χ ∧ w448691 a b χ'}
variable (D μ₀ Γ δ) in
def w413455 : Set (w295602 n ℂ → ℂ) := {F | ∃ f : w196953 D μ₀ → ℂ, w943200 Γ δ.factorial δ f ∧ ∀ μ B, w012146 D μ₀ μ B → (F μ = 0 ↔ f B = 0)}
variable (D μ₀ Γ δ) in
def K : Set (w295602 n ℂ) → Prop := w810138.F.v556251 (v202846 D μ₀) (w413455 D μ₀ Γ δ)
theorem v253188 (q : ℚ) : (q.num.natAbs : ℚ) = |q| * q.den := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
theorem w856249 (h : w837530.w384056 δ χ) : w448691 δ.factorial δ χ := fun i => ⟨Nat.dvd_factorial (χ i).den_pos (h i).2,
  ((le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.2 (χ i).den_pos)).trans_eq (v253188 _).symm).trans (Nat.cast_le.2 (h i).1)⟩
theorem w448691.ht (h : w448691 δ.factorial δ χ) (l : (δ + 1).factorial ≤ δ') : w837530.w384056 δ' χ := fun i =>
  have d := Nat.le_of_dvd δ.factorial_pos (h i).1
  ⟨(Nat.cast_le (α := ℚ).1 ((v253188 _).trans_le ((mul_le_mul (h i).2 (Nat.cast_le.2 d) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (Nat.cast_mul _ _).symm))).trans ((Nat.mul_le_mul_right _ δ.le_succ).trans l), d.trans ((Nat.factorial_le δ.le_succ).trans l)⟩
theorem w943200.mono (h : w943200 Γ a b f) (d : a ∣ a') (l : b ≤ b') : w943200 Γ a' b' f :=
  let ⟨k, u, χ, s⟩ := h
  ⟨k, u.trans l, χ, Submodule.span_mono (by exact fun _ ⟨χ', x, y, z⟩ => ⟨χ', x, y, fun i => ⟨(z i).1.trans d, (z i).2.trans (Nat.cast_le.2 l)⟩⟩) s⟩
theorem w943200.map (s : w943200 Γ a b f) (L : (w196953 D μ₀ → ℂ) →ₗ[ℂ] (w196953 D μ₀ → ℂ)) (h : ∀ k χ F, w232148 D μ₀ Γ k χ F → w232148 D μ₀ Γ' k χ (L F)) :
    w943200 Γ' a b (L f) :=
  let ⟨k, u, χ, s⟩ := s
  ⟨k, u, χ, Submodule.mem_comap.1 (Submodule.span_le.2 (by exact fun _ ⟨χ', x, y⟩ => Submodule.subset_span ⟨χ', h _ _ _ x, y⟩) s)⟩
theorem w186820 (g : w232148 D μ₀ Γ k χ f) (g' : w232148 D μ₀ Γ k' χ' f') : w232148 D μ₀ Γ (k + k') (χ + χ') (f * f') :=
  have s := (v071449.w326814 (v071449.w949758 g)).mul (v071449.w326814 (v071449.w949758 g'))
  ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun γ c μ B v => congrArg₂ (· * ·) (g.inv γ c μ B v) (g'.inv γ c μ B v),
    fun t u μ B v => s.index t u B ⟨μ, v⟩, fun μ B v =>
      let ⟨_, c⟩ := g.bdd μ B v; let ⟨_, c'⟩ := g'.bdd μ B v; ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩⟩
theorem w943200.mul (h : w943200 Γ a b f) (h' : w943200 Γ a b' f') : w943200 Γ a (b + b') (f * f') := by
  obtain ⟨k, u, χ, s⟩ := h
  obtain ⟨k', u', χ', s'⟩ := h'
  refine ⟨k + k', add_le_add u u', χ + χ', Submodule.span_mono ?_ ((Submodule.span_mul_span _ _ _).le (Submodule.mul_mem_mul s s'))⟩
  rintro _ ⟨F, ⟨ψ, x, y, z⟩, F', ⟨ψ', x', y', z'⟩, rfl⟩
  exact ⟨_, w186820 x x', fun t v => by rw [add_dotProduct, add_dotProduct, y t v, y' t v], fun i =>
    ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (z i).1 (z' i).1), (abs_add_le _ _).trans ((add_le_add (z i).2 (z' i).2).trans_eq
      (Nat.cast_add _ _).symm)⟩⟩
theorem w023002 : w943200 Γ a 0 (1 : w196953 D μ₀ → ℂ) :=
  have s := v071449.w380327.c (D := D) (μ₀ := μ₀) 1
  ⟨0, le_rfl, 0, Submodule.subset_span ⟨0, ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun _ _ _ _ _ => rfl, fun t u μ B v => s.index t u B ⟨μ, v⟩,
    fun _ _ _ => ⟨_, fun _ _ => (le_rfl : ‖(1 : ℂ)‖ ≤ _)⟩⟩, fun _ _ => rfl, fun _ => ⟨one_dvd _, by simp⟩⟩⟩
theorem w602807 {ι : Type} (s : Finset ι) {f : ι → w196953 D μ₀ → ℂ} (h : ∀ i, w943200 Γ a b (f i)) : w943200 Γ a (s.card * b) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using w023002
  | cons i s n e => rw [Finset.card_cons, Finset.prod_cons, add_one_mul, add_comm]; exact (h i).mul e
theorem w943200.v989340 (h : w943200 Γ a b f) : ∃ k ≤ b, ∃ (s : Finset (w295602 n ℚ)) (g : w295602 n ℚ → w196953 D μ₀ → ℂ),
    (∀ χ ∈ s, w448691 a b χ ∧ w232148 D μ₀ Γ k χ (g χ) ∧ ∀ χ' ∈ s, w822690 D χ χ') ∧ ∀ B, f B = ∑ χ ∈ s, g χ B := by
  classical
  obtain ⟨k, u, χ, h⟩ := h
  obtain ⟨m, c, F, rfl⟩ := Submodule.mem_span_set'.1 h
  choose ψ x y z using fun j => (F j).2
  refine ⟨k, u, Finset.univ.image ψ, fun χ B => ∑ j with ψ j = χ, (c j • (F j).1) B, fun χ v => ⟨?_, w514360 _ fun j w => ?_, fun χ' v' t w => ?_⟩,
    fun B => (Finset.sum_apply _ _ _).trans (Finset.sum_fiberwise_of_maps_to (fun j w => Finset.mem_image_of_mem _ w) _).symm⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    exact z j
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 w
    simpa using w775171 (x j) (x j) (c j) 0
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 v'
    exact (y j t w).trans (y j' t w).symm
theorem w137952 : w837530.w281062 D μ₀ Γ δ ⊆ w413455 D μ₀ Γ δ := fun _ ⟨k, u, s, g, x, y⟩ =>
  ⟨∑ χ ∈ s, g χ, ⟨k, u, s.eq_empty_or_nonempty.elim (fun e => ⟨0, by rw [e]; exact zero_mem _⟩) fun ⟨χ, v⟩ =>
    ⟨χ, sum_mem fun χ' w => Submodule.subset_span ⟨χ', (x χ' w).2.1, (x χ' w).2.2 χ v, w856249 (x χ' w).1⟩⟩⟩,
      fun μ B v => (y μ B v).trans (by rw [Finset.sum_apply])⟩
theorem w990103 (l : (δ + 1).factorial ≤ δ') : w413455 D μ₀ Γ δ ⊆ w837530.w281062 D μ₀ Γ δ' := fun _ ⟨_, h, y⟩ =>
  let ⟨k, u, s, g, x, e⟩ := h.v989340
  ⟨k, u.trans (δ.le_succ.trans ((Nat.self_le_factorial _).trans l)), s, g, fun χ v => ⟨(x χ v).1.ht l, (x χ v).2⟩,
    fun μ B v => (y μ B v).trans (by rw [e])⟩
theorem w133360 (l : δ ≤ δ') : w413455 D μ₀ Γ δ ⊆ w413455 D μ₀ Γ δ' := fun _ ⟨f, h, y⟩ => ⟨f, h.mono (Nat.factorial_dvd_factorial l) l, y⟩
theorem w622369 : w413455 D μ₀ Γ δ ⊆ w382262 D μ₀ Γ := fun _ h =>
  let ⟨k, _, s, g, x, y⟩ := w990103 le_rfl h; ⟨k, s, g, fun χ v => (x χ v).2, y⟩
theorem w431634 {F} (h : F ∈ w382262 D μ₀ Γ) : ∃ δ, F ∈ w413455 D μ₀ Γ δ := by
  obtain ⟨k, s, g, x, y⟩ := h
  obtain ⟨m, z⟩ := (((s ×ˢ Finset.univ).image fun p : _ × Fin n => max (p.1 p.2).num.natAbs (p.1 p.2).den).finite_toSet).bddAbove
  exact ⟨max k m, w137952 ⟨k, le_max_left _ _, s, g, fun χ v => ⟨fun i => max_le_iff.1 ((z (Finset.mem_image_of_mem _
    (Finset.mk_mem_product v (Finset.mem_univ i)))).trans (le_max_right _ _)), x χ v⟩, y⟩⟩
theorem w130284 (h : w888555 (v202846 D μ₀) (w382262 D μ₀ Γ)) : w873598 (w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ)) (K D μ₀ Γ) := by
  refine ⟨fun ⟨T, t, e⟩ => ⟨T, t.trans w622369, e⟩, ?_, fun l ⟨T, t, e⟩ => ⟨T, t.trans (w133360 l), e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ : ℕ => {μ ∈ v202846 D μ₀ | ∀ F ∈ T ∩ w413455 D μ₀ Γ δ, F μ = 0}) (range_nonempty _) (by
    rintro _ ⟨δ, rfl⟩
    exact ⟨_, inter_subset_left.trans t, rfl⟩)
  refine ⟨δ, _, inter_subset_right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := w431634 (t b)
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, w133360 (le_max_left _ _) b.2⟩⟩) a).2 f ⟨b, w133360 (le_max_right _ _) z⟩

def v481252 (γ : w473129 n) : w196953 D μ₀ → w196953 D μ₀ := v071449.v481252 (w656176 ℂ γ⁻¹)
theorem w873907 (γ β : w473129 n) (B : w196953 D μ₀) : v481252 (γ * β) B = v481252 γ (v481252 β B) := by
  rw [v481252, _root_.mul_inv_rev, w283727]; exact (v071449.w873907 _ _).symm
theorem w615177 (h : w232148 D μ₀ Γ k χ f) (u : γ ∈ Γ) (v : w012146 D μ₀ μ B) : f (v481252 γ B) = f B := h.inv _ (inv_mem u) μ B v
variable (c : w632472 D μ₀)
def H : Subgroup (w473129 n) where
  carrier := {γ | w509195 D μ₀ γ}
  mul_mem' := fun {γ β} u v => show w323984 D μ₀ _ by rw [w283727]; exact (c.grp _ _ u v).1
  one_mem' := show w323984 D μ₀ _ by rw [w533388]; exact ⟨by simp, by simp, by simp, by simp⟩
  inv_mem' := fun {γ} u => show w323984 D μ₀ _ by rw [← inv_eq_right_inv (w619373 γ).1]; exact (c.grp _ _ u u).2
variable {c}
theorem v099498 (h : γ ∈ H c) (v : w012146 D μ₀ μ B) : w012146 D μ₀ (ac γ μ) (v481252 γ B) := w509195.v099498 (inv_mem h :) v
theorem w828577 (h : γ ∈ H c) (m : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) (a : w232148 D μ₀ Γ k χ f) : w232148 D μ₀ Γ' k χ (f ∘ v481252 γ) :=
  ⟨a.holo.comp (fun B _ => (v071449.w439844 _ B).analyticWithinAt) fun _ ⟨_, v⟩ => ⟨_, v099498 h v⟩,
    fun _ _ v g d => (congrArg (f · * _) (v071449.w814182 _)).trans (a.wt _ _ (v099498 h v) g d),
    fun β u _ B v => (congrArg f (show v481252 γ (v481252 β⁻¹ B) = v481252 (γ * β⁻¹ * γ⁻¹) (v481252 γ B) by
      rw [← w873907, ← w873907, inv_mul_cancel_right])).trans (w615177 a (m _ (inv_mem u)) (v099498 h v)),
    fun s u _ B v => (congrArg f ((v071449.w873907 _ _).trans ((congrArg (v071449.v481252 · B) (w509195.v885041 (inv_mem h :) u).symm).trans
      (v071449.w873907 _ _).symm))).trans (a.index s u _ _ (v099498 h v)),
    fun μ B v => (a.bdd μ B v).imp fun _ e b t => (congrArg (‖f ·‖) ((v071449.w873907 _ _).trans (congrArg (v071449.v481252 · B) (by
      rw [← w431701]; exact (Matrix.map_mul (f := ofRealHom)).symm)))).trans_le (e _ (c.grp _ _ t (inv_mem h :)).1)⟩
variable (c)
include c
theorem w724713 : K D μ₀ Γ δ V ↔ V ⊆ v202846 D μ₀ ∧ ∀ y B, w012146 D μ₀ y B → y ∉ V → ∃ f : w196953 D μ₀ → ℂ, w943200 Γ δ.factorial δ f ∧ f B ≠ 0 ∧
    ∀ x ∈ V, ∀ B', w012146 D μ₀ x B' → f B' = 0 := by
  classical
  refine w844588.trans (and_congr_right fun _ => ⟨fun h y B v z => ?_, fun h y u z => ?_⟩)
  · obtain ⟨F, ⟨f, s, e⟩, p, q⟩ := h y v.1 z
    exact ⟨f, s, mt (e y B v).2 p, fun x u B' w => (e x B' w).1 (q x u)⟩
  obtain ⟨B, v⟩ := c.ex y u
  obtain ⟨f, s, p, q⟩ := h y B v z
  obtain ⟨k, -, t, g, x, e⟩ := s.v989340
  refine ⟨fun μ => if ∀ B, w012146 D μ₀ μ B → f B = 0 then 0 else 1, ⟨f, s, fun μ B u => ⟨fun e => by_contra fun z =>
    one_ne_zero ((if_neg fun y => z (y B u)).symm.trans e), fun z => if_pos fun B' u' => ?_⟩⟩,
    (if_neg fun y => p (y B v)).trans_ne one_ne_zero, fun x u => if_pos (q x u)⟩
  obtain ⟨w, d, rfl⟩ := c.two μ B' B u' u
  rw [e, ← Finset.sum_congr rfl fun χ v => (x χ v).2.1.wt μ B' u' w d, ← Finset.sum_mul]
  exact mul_eq_zero_of_left ((e _).symm.trans z) _
theorem v308409 (a : v724242 D μ₀ Γ) (h : w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) V) : v609327 ac Γ V ⊆ V :=
  fun _ ⟨_, u, x, v, e⟩ => (c.v954721 a h).le ⟨x, v, e ▸ v048702 u x⟩
omit c in
theorem w365333 (h : w837530.v185394 D μ₀ Γ i) : v724242 D μ₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (nm : ∀ γ ∈ H c, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N)
include nm
theorem w761625 (h : γ ∈ H c) (v : K D μ₀ N δ V) : K D μ₀ N δ (ac γ '' V) := by
  rw [w724713 c] at v ⊢
  refine ⟨forall_mem_image.2 fun x u => w509195.v509008 h (v.1 u), fun y B w z => ?_⟩
  obtain ⟨f, s, p, q⟩ := v.2 _ _ (v099498 (inv_mem h) w) fun u => z ⟨_, u, w983805 γ⁻¹ y⟩
  exact ⟨_, s.map (LinearMap.funLeft ℂ ℂ (v481252 γ⁻¹)) fun _ _ _ => w828577 (inv_mem h) (nm _ (inv_mem h)), p,
    forall_mem_image.2 fun x u B' w => q x u _ (w983805 γ x ▸ v099498 (inv_mem h) w)⟩
theorem w934142 (h : w837530.v185394 D μ₀ N i) (l : Γ ≤ H c) (v : K D μ₀ N δ V) : K D μ₀ Γ (i ^ 2 * δ) (v609327 ac Γ V) := by
  have w136914 := v308409 c (w365333 h) (v.imp fun T t => ⟨t.1.trans w622369, t.2⟩)
  obtain ⟨-, S, s1, s2⟩ := h
  obtain ⟨Q, _, o, w802905, w538570, w179563⟩ := w399838.B.w625294.v302180 (Λ := Γ) fun γ u => s2 γ (l u)
  replace w802905 := w802905.trans s1
  refine (w724713 c).2 ⟨fun _ ⟨γ, u, x, w, e⟩ => e ▸ w509195.v509008 (l u) (((w724713 c).1 v).1 w), fun y B w z => ?_⟩
  choose f f1 f2 w207706 using fun q => ((w724713 c).1 (w761625 c nm (l (inv_mem (w538570 q))) v)).2 y B w fun ⟨x, u, e⟩ =>
    z ⟨_, inv_mem (w538570 q), x, u, e.symm⟩
  have h1 := w602807 Finset.univ f1
  have h2 : (∏ q, f q) B ≠ 0 := (Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => f2 q)
  have h3 : ∀ γ ∈ Γ, ∀ x ∈ V, ∀ B', w012146 D μ₀ (ac γ x) B' → (∏ q, f q) B' = 0 := fun γ u x t B' w =>
    (w179563 γ u).1.elim fun q d => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      (w207706 q _ ⟨_, w136914 ⟨_, d, x, t, rfl⟩, by rw [w452023, w983805]⟩ B' w))
  generalize ∏ q, f q = g at h1 h2 h3
  obtain ⟨q₀, d⟩ := (w179563 1 (one_mem _)).1
  rw [mul_one] at d
  obtain ⟨j, w630743, w367541⟩ : ∃ j < Fintype.card Q, ∑ q, g (v481252 (o q) B) ^ (j + 1) ≠ 0 := by_contra fun e => h2 (by
    obtain ⟨_, -, t, g', x, y⟩ := h1.v989340
    rw [y, ← Finset.sum_congr rfl fun χ u => w615177 (x χ u).2.1 d w, ← y]
    exact w399838.B.w625294.v844016 (fun q => g (v481252 (o q) B)) (fun j u => by_contra fun t => e ⟨j, u, t⟩) q₀)
  have e : ∀ F : w196953 D μ₀ → ℂ, (∑ q, LinearMap.funLeft ℂ ℂ (v481252 (o q))) F = fun B => ∑ q, F (v481252 (o q) B) := fun F =>
    (LinearMap.sum_apply _ _ _).trans (funext fun B => Finset.sum_apply _ _ _)
  have a := (w602807 (Finset.range (j + 1)) fun _ => h1).map (Γ' := Γ) (∑ q, LinearMap.funLeft ℂ ℂ (v481252 (o q))) fun k χ F a => by
    have b := w514360 Finset.univ fun q _ => w828577 (l (w538570 q)) (nm _ (l (w538570 q))) a
    rw [e]
    refine ⟨b.holo, b.wt, fun β u x B' t => ?_, b.index, b.bdd⟩
    obtain ⟨π, p⟩ := (w179563 _ (inv_mem u)).2
    exact (π.sum_comp fun q => F (v481252 (o q) (v481252 β⁻¹ B'))).symm.trans (Finset.sum_congr rfl fun q _ => (congrArg F (by
      rw [← w873907, ← w873907, inv_mul_cancel_right])).trans (w615177 a (p q) (v099498 (l (w538570 q)) t)))
  rw [e, Finset.prod_const, Finset.card_range] at a
  have i0 := w630743.trans_le w802905
  refine ⟨_, a.mono (Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left _ (pow_pos (Nat.zero_lt_of_lt i0) 2)))
    ((Nat.mul_le_mul i0 (Nat.mul_le_mul_right δ w802905)).trans_eq (by ring)), w367541, ?_⟩
  rintro _ ⟨γ, u, x, t, rfl⟩ B' w
  exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ (mul_mem (w538570 q) u) x t _ (w452023 _ γ x ▸ v099498 (l (w538570 q)) w))).trans
    (zero_pow j.succ_ne_zero)
omit c nm in
@[reducible] def w845128 (n : ℕ) : MulAction (w473129 n) (w295602 n ℂ) where
  smul := ac
  one_smul := w133153
  mul_smul := w452023
attribute [local instance] w845128
theorem w020806 (aut : w781405) (sp : w998125) (w685942 : w999437) (p : μ₀ ∈ w715738 D) (h : w837530.v185394 D μ₀ N i) (h' : w837530.v185394 D μ₀ Γ R) (l : N ≤ Γ) :
    ∃ T : Finset (w473129 n), T.card ≤ i ∧ w297251 Γ T (i ^ 2) (w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ N)) (w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ))
      (w733592 D μ₀ N) (w733592 D μ₀ Γ) (K D μ₀ N) (K D μ₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have d := w685942 _ D μ₀ p N (w365333 h)
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, w130284 d, w130284 (w685942 _ D μ₀ p Γ (w365333 h')),
    (w130284 d).w484959 ((w724713 c (δ := 0)).2 ⟨empty_subset _, fun _ _ _ _ => ⟨1, w023002, one_ne_zero, nofun⟩⟩), fun Y Z y z =>
      w844588.2 ⟨union_subset (w844588.1 y).1 (w844588.1 z).1, fun x u n =>
        let ⟨_, w747348, w583709, w462446⟩ := (w844588.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, w915672⟩ := (w844588.1 z).2 x u fun v => n (.inr v)
        ⟨_, w242371 w747348 c1, mul_ne_zero w583709 c2, fun σ v => mul_eq_zero.2 (v.imp (w462446 σ) (w915672 σ))⟩⟩, d, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun F m => (z m).imp fun f y => ⟨y.1.map .id fun _ _ _ a =>
      ⟨a.holo, a.wt, fun γ g => a.inv γ (l g), a.index, a.bdd⟩, y.2⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => w844588.2 ⟨(sInter_subset_of_mem v).trans (w844588.1 (k V v)).1, fun x u z => ?_⟩,
    fun k => ⟨fun γ g => w761625 c nm (h'.1 γ g) k, w934142 c nm h h'.1 k⟩, v308409 c (w365333 h'), fun Y => ?_, fun z => ⟨(sp _ D μ₀ p N _ (w365333 h) z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => w399838.B.w529675.v042732 (v308409 c (w365333 h) y) u⟩
  · obtain ⟨W, w, y⟩ : ∃ W ∈ 𝒱, x ∉ W := by simpa using z
    exact ((w844588.1 (k W w)).2 x u y).imp fun F a => ⟨a.1, a.2.1, fun σ s => a.2.2 σ (s W w)⟩
  · simp only [w267783 aut p]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (w182079 l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t,
      e'.trans ((congrArg _ e).trans (w182079 l))⟩⟩
  · intro γ g
    replace g : γ ∈ H c := h'.1 γ g
    obtain ⟨U, u, t, rfl⟩ := (w267783 aut p).1 z
    obtain ⟨U', u', e⟩ := w459572 g u
    refine (w267783 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨β, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ g β v, _, ⟨x, m, rfl⟩, show ac γ _ = _ by rw [w452023, w983805, w452023]⟩
    · rintro _ ⟨β, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (inv_mem g) β v, x, m, rfl⟩, show ac γ _ = _ by simp only [← w452023]; simp [mul_assoc]⟩
end w175273.w363439
namespace w837530
open w581521 w175273 w175273.w363439 w299695

theorem w033634 (aut : w781405) (sp : w998125) (w685942 : w999437) : w950072 := fun n D μ₀ p Λ Γ R C w641148 _ a b w097175 h => by
  have c : v071449.w632472 D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => w738394.w136555 aut p, fun _ _ _ => w738394.w298229 aut p⟩
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', w368369, w740169⟩ := a.2
  obtain ⟨N, U, n1, w570428, w074350, w809400, w888237⟩ := w399838.B.w529675.v537254 (H := H c) t2 w740169
  have i : v185394 D μ₀ N (R * R).factorial := ⟨fun γ g => b.1 γ (n1 g), U, w809400.trans (Nat.factorial_le (Nat.mul_le_mul t1 w368369)), w888237⟩
  obtain ⟨P, -, u⟩ := w020806 c w074350 aut sp w685942 p i b n1
  obtain ⟨Q, w087246, q⟩ := w020806 c w074350 aut sp w685942 p i a w570428
  let := w845128 n
  refine w487884 (fun x => (x + 1).factorial) id (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (w990103 l), e⟩) (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans w137952, e⟩)
    (fun x => x.le_succ.trans (Nat.self_le_factorial _)) (u.up (pow_pos (Nat.factorial_pos _) 2) (q.v105279 (w487884 (K := v468098 D μ₀ Λ) id
      (fun x => (x + 1).factorial) (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (w137952.trans (w133360 l)), e⟩)
      (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans (w990103 le_rfl), e⟩) (fun _ => le_rfl) h fun _ => le_rfl))) fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.v570375 (Nat.le_add_left _ _)).mul (Le.v570375 (Nat.le_add_left _ _))).v576702
  have s : ∀ {x a}, Le 99 (x + R) a → a ≤ w399838.A 1 (x + R) := fun l =>
    have : 65536 ≤ R := w641148
    (w938564 (w524132.mono w641148 (Nat.le_add_left _ _)) l).trans (w978724 (by omega) (by omega))
  exact s (((f.pow Le.v952775).mul ((Le.pow Le.v952775 (Le.v558824 w087246 f)).mul ((Le.v558824 w087246 f).mul (Le.v570375 ((w097175
    (s (((f.pow Le.v952775).mul (Le.v570375 (Nat.le_add_right _ _))).add Le.v952775).v576702)).trans (Nat.le_add_right _ _)))))).add Le.v952775).v576702
theorem v498322 (a : w481439) (x : w037870) (emb : w420961) (grp : w993993) (w095070 : w772392) (aut : w781405) (w603763 : w594480) (sp : w998125) : w950072 :=
  w033634 aut sp (w852706 a.b.w866508 x.base emb grp w095070 aut w603763)
end w837530
