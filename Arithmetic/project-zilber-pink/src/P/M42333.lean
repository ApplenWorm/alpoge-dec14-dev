import P.M80360
import P.M48400
import P.M53158
import P.M40905
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.w794653
open MvPolynomial Matrix W W.w438850 w632733.A w926680.w386578
open w581521.w964983.P w581521.L w810138.w250134 Filter Topology
open w964983 (v930430 v376252 w731612 v276258 w388141)
variable {D : w063846} {Γ Γ' : Subgroup (w473129 D.n)} {γ : w473129 D.n} {y : w295602 D.n ℝ} {k p n : ℕ} {f 𝒥 : w295602 D.n ℝ → ℂ} {κ : Type}
  {z : w295602 D.n ℝ → κ → ℂ}
theorem w484330 : w380327 D Γ 1 k f ↔ f ∈ D.w414667 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y := by
  exact J.w484330
theorem v905798 (h : γ ∈ D.w499190 3) : w323984 D.L D.y₀ γ := by
  exact (((w229411 D 3).1 γ).1 h).1
theorem w507632 (h : γ ∈ D.w499190 3) (m : w467740 D k y) : w467740 D k (v089970 γ y) := by
  have e : w039537 (w277309 γ) y = v089970 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have i : w277309 γ * w277309 γ⁻¹ = 1 := (w619373 γ).1
  simpa only [one_pow, mul_one, e] using w569026.w708367.w626678 (α := w277309 γ) ((w229411 D 3).2 γ (v905798 h)) (w569026.w708367.w328507 _)
    ((congrArg (w921278 1) (inv_eq_right_inv i)).mpr (w569026.w708367.w328507 γ⁻¹.1)) m

theorem w972899 {ι : Type} {g h : ι → w295602 D.n ℝ → ℂ} (hg : ∀ j, D.w750543 (g j)) (hh : ∀ j, D.w750543 (h j)) (n0 : ∀ y ∈ D.X, ∃ j, g j y ≠ 0)
    (e : ∀ i j, ∀ y ∈ D.X, h i y * g j y = h j y * g i y) : ∃ φ, D.w750543 φ ∧ ∀ j, ∀ y ∈ D.X, h j y = φ y * g j y := by
  choose G g1 g2 using hg
  choose H h1 h2 using hh
  have : Nonempty ι := (n0 _ w350410).nonempty
  choose! j hj using show ∀ v ∈ D.co D.y₀ '' D.X, ∃ j, G j v ≠ 0 by
    rintro _ ⟨y, m, rfl⟩
    exact (n0 y m).imp fun j a => g2 j y m ▸ a
  have e2 : ∀ i, ∀ v ∈ D.co D.y₀ '' D.X, H i v = H (j v) v * (G (j v) v)⁻¹ * G i v := by
    rintro i _ ⟨y, m, rfl⟩
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ (hj _ ⟨y, m, rfl⟩), ← g2 _ y m, ← g2 _ y m, ← h2 _ y m, ← h2 _ y m, e _ _ y m]
  refine ⟨_, ⟨fun v => H (j v) v * (G (j v) v)⁻¹, fun v m => ?_, fun _ _ => rfl⟩, fun i y m => by
    rw [h2 i y m, g2 i y m]; exact e2 i _ ⟨y, m, rfl⟩⟩
  refine ((h1 (j v) v m).mul ((g1 (j v) v m).inv (hj v m))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [(g1 (j v) v m).continuousWithinAt.tendsto.eventually_ne (hj v m), self_mem_nhdsWithin] with w a b
  exact (eq_mul_inv_iff_mul_eq₀ a).2 (e2 _ w b).symm

variable (D Γ p n 𝒥 z) in
structure w886607 : Prop where
  n0 : 0 < n
  w271445 : ∀ y ∈ D.X, 𝒥 y ≠ 0
  z0 : ∀ y ∈ D.X, z y ≠ 0
  ir : D.w346320 D.X
  w457948 : ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous n → (fun y => 𝒥 y * eval (z y) P) ∈ D.w414667
  law : ∀ γ ∈ Γ, ∀ y ∈ D.X, ∃ σ : ℂ, z (v089970 γ y) = σ • z y ∧ 𝒥 (v089970 γ y) * σ ^ n = D.w825404 (v930430 D γ) y ^ p * 𝒥 y
section
variable (h : w886607 D Γ p n 𝒥 z) {j : ℕ} {P : MvPolynomial κ ℂ}
include h
theorem w886607.v762676 (hP : P.IsHomogeneous (n * j)) : w380327 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P := by
  refine w484330.2 ⟨?_, fun γ a y m => ?_⟩
  · replace hP : P ∈ homogeneousSubmodule κ ℂ n ^ j := by
      rwa [← homogeneousSubmodule_one_pow, ← pow_mul, homogeneousSubmodule_one_pow]
    induction j generalizing P with
    | zero =>
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (pow_zero (homogeneousSubmodule κ ℂ n) ▸ hP)
      exact w887782 ((w902096 D).algebraMap_mem c) fun y _ => by simp
    | succ j ih =>
      refine Submodule.mul_induction_on (C := fun P => (fun y => 𝒥 y ^ (j + 1) * eval (z y) P) ∈ D.w414667)
        (pow_succ (homogeneousSubmodule κ ℂ n) j ▸ hP) (fun a ha b hb => ?_) fun a b ha hb => ?_
      · exact w887782 ((w902096 D).mul_mem (ih ha) (h.w457948 b hb)) fun y _ => by simp only [map_mul, Pi.mul_apply]; ring
      · exact w887782 ((w902096 D).add_mem ha hb) fun y _ => by simp only [map_add, Pi.add_apply]; ring
  · obtain ⟨σ, e1, e2⟩ := h.law γ a y m
    rw [e1, w615984 hP, pow_mul, pow_mul, ← mul_assoc, ← mul_pow, e2, mul_pow, mul_assoc]
theorem w886607.w857491 (hP : P.IsHomogeneous j) : w380327 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P ^ n := by
  have := h.v762676 (P := P ^ n) (mul_comm j n ▸ hP.pow n)
  simpa only [_root_.map_pow] using this
theorem w886607.nz (m : y ∈ D.X) {c : ℂ} (e : 𝒥 y ^ j * c ^ n = 0) : c = 0 := by
  exact pow_eq_zero_iff h.n0.ne' |>.1 ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (h.w271445 y m)))
theorem w886607.v193183 (hf : D.w750543 f) (hP : P.IsHomogeneous j) (e : ∀ y ∈ D.X, eval (z y) P ≠ 0 → f y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, eval (z y) P = 0 := by
  refine (h.ir _ _ hf (w484330.1 (h.w857491 hP)).1.1 fun y m => ?_).imp_right fun a y m => h.nz m (a y m)
  by_cases c : eval (z y) P = 0
  · rw [c, zero_pow h.n0.ne', mul_zero, mul_zero]
  · rw [e y m c, zero_mul]
theorem w886607.w403806 : w346320 D.X 1 z := by
  intro j j' P P' a b e
  refine (h.v193183 (w484330.1 (h.w857491 a)).1.1 b fun y m c => ?_).imp_left fun a y m => h.nz m (a y m)
  rw [(mul_eq_zero.1 ((map_mul _ _ _).symm.trans (e y m))).resolve_right c, zero_pow h.n0.ne', mul_zero]
theorem w886607.w942729 {e Δ Q : ℕ} {B : ℝ} (w845117 : ∀ j N (f : Fin N → w295602 D.n ℝ → ℂ), (∀ i, w380327 D Γ 1 (p * j) (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → N ≤ Δ * (j + 1) ^ e) {S : Set _} (s1 : ∀ y ∈ S, y ∈ D.X ∧ v413262 B (z y))
    (s2 : ∀ j ≤ Q, ∀ f, w380327 D Γ 1 (p * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) : w943200 D.X 1 z e Δ Q B := by
  refine ⟨h.w403806, fun j N P a b => ?_, S, fun y m => (s1 y m).1, fun y m => by simpa using (s1 y m).2.2, fun j l P a b y m =>
    h.nz m (s2 j l _ (h.w857491 a) (fun y m => by rw [b y m, zero_pow h.n0.ne', mul_zero]) y m)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.z0 _ w350410)
  have x := isHomogeneous_X_pow (R := ℂ) i (n * j - j)
  refine w845117 j N _ (fun t => h.v762676 (P := P t * X i ^ (n * j - j)) ?_) (Fintype.linearIndependent_iff.2 fun c hc => ?_)
  · simpa only [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left j h.n0)] using IsHomogeneous.mul (a t) x
  refine Fintype.linearIndependent_iff.1 b c (funext fun y => ?_)
  rcases h.w403806 _ _ (∑ t, c t • P t) _ ((homogeneousSubmodule κ ℂ j).sum_mem fun t _ => Submodule.smul_mem _ _ (a t)) x
    fun y m => mul_left_cancel₀ (pow_ne_zero j (h.w271445 y m)) (by
      simpa [Finset.sum_mul, Finset.mul_sum, smul_eval, mul_assoc, mul_left_comm] using congrFun hc ⟨y, m⟩) with q | q
  · simpa [smul_eval] using q y y.2
  · exact absurd (by simpa using q _ w350410) (not_and_of_not_left _ hi)

theorem w886607.gen [Fintype κ] {e Δ Q m ρ δ : ℕ} {B β β' : ℝ} (w942729 : w943200 D.X 1 z e Δ Q B) (w858269 : 0 ≤ B) (w277002 : 0 ≤ β)
    (hQ : n * (k + δ) + n * δ ≤ Q) {𝒟 : Fin m → MvPolynomial κ ℂ} (d1 : ∀ j, w734571 β δ (𝒟 j)) (d0 : ∀ y ∈ D.X, ∃ j, eval (z y) (𝒟 j) ≠ 0)
    (hρ : (m + 1) * (Δ * (n * (k + δ) + 1) ^ e) ≤ ρ) (w747348 : n * β ≤ β') (w583709 : ρ + ρ * (2 + (n * β + Q * B) + ρ) ≤ β')
    (w244205 : ∀ f g φ, w380327 D Γ 1 (p * k + p * δ) f → w380327 D Γ 1 (p * δ) g → (∃ y ∈ D.X, g y ≠ 0) → D.w750543 φ →
      (∀ y ∈ D.X, f y = φ y * g y) → w380327 D Γ 1 (p * k) φ) :
    ∃ N ≤ ρ, ∃ ψ : w295602 D.n ℝ → Fin N → ℂ, (∀ t, w380327 D Γ 1 (p * k) (ψ · t)) ∧ (∀ f ∈ D.w414667, ∀ i (Q : MvPolynomial κ ℂ),
      Q.IsHomogeneous i → (∃ y ∈ D.X, eval (z y) Q ≠ 0) → (∀ j, ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + n * k) ∧ ∀ y ∈ D.X,
        eval (z y) Q ≠ 0 → f y / 𝒥 y ^ k * eval (z y) (𝒟 j) = eval (z y) R) → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) ∧
      ∀ y ∈ D.X, ∀ b, v413262 b (z y) → v413262 (β' + n * (k + δ) * b) (Sum.elim (fun i => (𝒥 y * z y i ^ n) ^ k) (ψ y)) := by
  have e1 := fun j => (d1 j).pow n
  obtain ⟨N, n1, R, r1, r2, w080042⟩ := w553143 w942729 w858269 (by positivity) hQ e1 hρ
  have w586492 : ∀ y ∈ D.X, ∃ j, 𝒥 y ^ δ * eval (z y) (𝒟 j ^ n) ≠ 0 := fun y m => (d0 y m).imp fun j a c =>
    a (h.nz m (by rwa [_root_.map_pow] at c))
  choose ψ p1 p2 using fun t => w972899 (fun j => (w484330.1 (h.v762676 (e1 j).1)).1.1) (fun j => (w484330.1 (h.v762676 (r1 t j).1)).1.1) w586492
    fun i j y m => by
      have := r2 t i j y m
      rw [map_sub, map_mul, map_mul] at this
      linear_combination 𝒥 y ^ (k + δ) * 𝒥 y ^ δ * this
  refine ⟨N, n1, fun y t => ψ t y, fun t => (w586492 _ w350410).elim fun j a => w244205 _ _ _ (mul_add p k δ ▸ h.v762676 (r1 t j).1) (h.v762676 (e1 j).1)
    ⟨_, w350410, a⟩ (p1 t) (p2 t j), fun f w357546 i Q w087246 ⟨y₀, w105579, w358612⟩ w862949 => ?_, fun y m b ⟨z0, l, w702372, l1⟩ => ?_⟩
  · choose R' t1 t2 using w862949
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.n0.ne'
    have w823203 : ∀ j, (R' j * 𝒟 j ^ n).IsHomogeneous ((n + 1) * (k + δ)) := fun j => by
      convert (t1 j).mul ((d1 j).1.pow n) using 1
      rw [Nat.succ_eq_add_one]; ring
    have w748634 : ∀ j, ∀ y ∈ D.X, f y * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ (n + 1))) - 𝒥 y ^ (k + δ) * eval (z y) (R' j * 𝒟 j ^ n) = 0 := fun j =>
      (h.v193183 ((w902096 D).sub_mem ((w902096 D).mul_mem w357546 (w484330.1 (h.v762676 (e1 j).1)).1) (w484330.1 (h.v762676 (w823203 j))).1).1 w087246 fun y m c => by
        have := pow_ne_zero k (h.w271445 y m)
        simp only [Pi.sub_apply, Pi.mul_apply, map_mul, _root_.map_pow, ← t2 j y m c, Nat.succ_eq_add_one]
        field_simp
        ring).resolve_right fun a => w358612 (a _ w105579)
    obtain ⟨c, hc⟩ := w080042 _ w823203 fun i j y m => mul_left_cancel₀ (pow_ne_zero (k + δ) (h.w271445 y m)) (by
      rw [map_sub, map_mul _ _ (_ ^ n.succ), map_mul _ _ (_ ^ n.succ)]
      linear_combination eval (z y) (𝒟 i ^ (n + 1)) * w748634 j y m - eval (z y) (𝒟 j ^ (n + 1)) * w748634 i y m)
    refine ⟨c, fun y m => (w586492 y m).elim fun j a => mul_right_cancel₀ a ((sub_eq_zero.1 (w748634 j y m)).trans ?_)⟩
    rw [hc j y m, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_left_comm, p2 t j y m, mul_assoc]
  · obtain ⟨j, a⟩ := w586492 y m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have w271445 := h.w271445 y m
    refine ⟨fun c => pow_ne_zero k (mul_ne_zero w271445 (pow_ne_zero n hi)) (congrFun c (.inl i)),
      l ^ (n * (k + δ)) * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ n)) / 𝒥 y ^ (k + δ), div_ne_zero (mul_ne_zero (pow_ne_zero _ w702372) a)
      (pow_ne_zero _ w271445), ?_⟩
    rintro (i | t)
    · refine w249835.mono (B := n * β + (n * δ : ℕ) * b + (n * k : ℕ) * b) ?_ (by push_cast; linarith)
      convert w249835.mul ((e1 j).2 b (l • z y) l1) (w249835.pow (l1 i) (n * k)) using 1
      rw [w615984 (e1 j).1, Sum.elim_inl]
      field_simp
      ring
    · refine w249835.mono ?_ (show β' + (n * (k + δ) : ℕ) * b ≤ _ by push_cast; rfl)
      convert ((r1 t j).mono w583709).2 b (l • z y) l1 using 1
      rw [w615984 (r1 t j).1, Sum.elim_inr, div_mul_eq_mul_div, mul_assoc, mul_comm _ (ψ t y), ← p2 t j y m]
      field_simp
end

theorem w681958 (cn : w731612) (δ : w473129 D.n) (h : γ ∈ D.w499190 3) (m : y ∈ D.X) :
    v276258 D δ k f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * v276258 D (δ * γ) k f y := by
  rw [v276258, v276258, w099627, (w733844 cn (v905798 h) m).2.1, w964983.P.w963817, mul_pow, mul_div_assoc', mul_comm (_ ^ k) (_ ^ k),
    mul_div_mul_left _ _ (pow_ne_zero k (w733844 cn (v905798 h) m).1)]
theorem w076828 (cn : w731612) (L : Γ ≤ D.w499190 3) (hf : w380327 D Γ 1 k f) (h : γ ∈ Γ) (m : y ∈ D.X) : v276258 D γ k f y = f y := by
  rw [v276258, (w484330.1 hf).2 γ h y m, mul_div_cancel_left₀ _ (pow_ne_zero k (w733844 cn (v905798 (L h)) m).1)]
theorem trace (cn : w731612) (w092225 : w388141) (L : Γ ≤ D.w499190 3) (L' : Γ' ≤ D.w499190 3) [Fintype (Γ ⧸ Γ'.subgroupOf Γ)] (hf : w380327 D Γ' 1 k f) :
    w380327 D Γ 1 k fun y => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, v276258 D (q.out⁻¹ : Γ) k f y := by
  refine w484330.2 ⟨w473002 _ fun q => ((w092225 D).2.2 _ k f (v905798 (L (q.out⁻¹).2))).1 (w484330.1 hf).1, fun γ a y m => ?_⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) _ _ fun q => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) ((⟨γ, a⟩⁻¹ : Γ) • q.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  rw [w681958 cn _ (L a) m, MulAction.toPerm_apply, e, smul_eq_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  congr 1
  have l := L (q.out⁻¹ * ⟨γ, a⟩).2
  have := (w076828 cn L' hf (h⁻¹).2 (w893910 (v905798 l) m)).symm.trans (w681958 cn _ l m)
  exact (div_eq_iff (pow_ne_zero k (w733844 cn (v905798 l) m).1)).2 (this.trans (mul_comm _ _))

theorem w258983 {P Q : ℕ → Prop} (a : w810138.w143928 P) (b : w810138.w143928 Q) : w810138.w143928 fun M => P M ∧ Q M := by
  obtain ⟨⟨m, m0, a⟩, m', m1, b⟩ := And.intro a b
  exact ⟨_, Nat.mul_pos m0 m1, fun M M0 d => ⟨a M M0 (dvd_of_mul_right_dvd d), b M M0 (dvd_of_mul_left_dvd d)⟩⟩
theorem w974367 {g M N : ℕ} (n0 : 0 < N) : ∃ ι : w810138.w529675 g M → w810138.w529675 g (M * N), ∀ τ i, w810138.w814753 (M * N) τ (ι i) = w810138.w814753 M τ i := by
  refine ⟨fun i a => ⟨i a * N, Nat.mul_lt_mul_of_pos_right (i a).2 n0⟩, fun τ i => congrArg (w810138.w456816 τ) (funext fun a => ?_)⟩
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n0.ne')
theorem w306998 {x : κ → ℂ} {β β' : ℝ} (h : v413262 β x) (l : β ≤ β') : v413262 β' x := by
  exact ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => w249835.mono (a.2 i) l⟩⟩
theorem w185353 (M p b n G c₁ w144888 cd cr cs w130284 : ℕ) : ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ a : ℕ, ∀ W, 2 ≤ W →
    W * (W + 6 * (M * (3 * W)) ^ 2) ^ w144888 ≤ W ^ a₁ ∧ W ^ cd * W ^ a₁ * p ^ n ≤ W ^ a₂ ∧ (W ^ a₂ + 2) ^ cr ≤ W ^ a₃ ∧
    W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) ≤ W ^ a₄ ∧ (W + W ^ a₁ + p * W ^ a₄) ^ cs ≤ W ^ a₅ ∧
    ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ w130284 ≤ W ^ a₆ ∧ (M * (3 * W)) ^ G ≤ W ^ a₇ ∧
    W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr ≤ W ^ a₈ ∧ (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) ≤ W ^ a₉ ∧
    b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) ≤ W ^ a₀ ∧
    W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ w130284 + W * W ^ c₁)) ≤ W ^ a := by
  obtain ⟨a₁, p1⟩ : w497977 fun W => W * (W + 6 * (M * (3 * W)) ^ 2) ^ w144888 := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a₂, p2⟩ : w497977 fun W => W ^ cd * W ^ a₁ * p ^ n := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a₃, w042049⟩ : w497977 fun W => (W ^ a₂ + 2) ^ cr := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a₄, w182631⟩ : w497977 fun W => W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a₅, w682313⟩ : w497977 fun W => (W + W ^ a₁ + p * W ^ a₄) ^ cs := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a₆, w734003⟩ : w497977 fun W => ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ w130284 := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a₇, w868376⟩ : w497977 fun W => (M * (3 * W)) ^ G := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a₈, w849435⟩ : w497977 fun W => W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a₉, w268965⟩ : w497977 fun W => (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a₀, p0⟩ : w497977 fun W => b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a, p⟩ : w497977 fun W => W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ w130284 + W * W ^ c₁)) := by
    repeat' with_reducible first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, fun W h => ⟨p1 W h, p2 W h, w042049 W h, w182631 W h, w682313 W h, w734003 W h, w868376 W h, w849435 W h, w268965 W h, p0 W h, p W h⟩⟩

theorem v105279 (cn : w731612) (w092225 : w388141) {Y N : ℕ} (L : Γ ≤ D.w499190 3) (L' : w816164 D Γ' Y) {ψ : w295602 D.n ℝ → Fin N → ℂ}
    (h1 : ∀ t, w380327 D Γ' 1 (p * k) (ψ · t)) (h2 : ∀ f, w380327 D Γ 1 (p * k) f → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) :
    ∃ φ : w295602 D.n ℝ → Fin N → ℂ, Span D D.X (w380327 D Γ 1 (p * k)) φ ∧ ∀ y ∈ D.X, ∀ β β' : ℝ, 0 ≤ β + k * β' → z y ≠ 0 →
      (∀ γ ∈ Γ, z (v089970 γ y) ≠ 0 ∧ v413262 β (Sum.elim (fun i => z (v089970 γ y) i ^ k) (ψ (v089970 γ y))) ∧
        v413262 β' (Sum.elim (z (v089970 γ y)) (D.w825404 (v930430 D γ) y ^ p • z y))) → v413262 (Y + Y * (β + k * β')) (Sum.elim (fun i => z y i ^ k) (φ y)) := by
  have _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Subgroup.fintypeOfIndexNeZero (mt (Subgroup.relIndex_eq_zero_of_le_right L) L'.2.1.ne')
  have c1 : (Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℝ) ≤ Y := Nat.cast_le.2 (Nat.card_eq_fintype_card.ge.trans
    ((Subgroup.relIndex_le_of_le_right L L'.2.1.ne').trans L'.2.2))
  refine ⟨fun y t => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, v276258 D (q.out⁻¹ : Γ) (p * k) (ψ · t) y, ⟨fun t => trace cn w092225 L L'.1 (h1 t),
    fun f hf => ?_⟩, fun y m β β' w277002 z0 h => ?_⟩
  · obtain ⟨c, hc⟩ := h2 f hf
    refine ⟨(Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℂ)⁻¹ • c, fun y m => ?_⟩
    rw [smul_dotProduct, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← w076828 cn L hf (q.out⁻¹).2 m, v276258, hc _ (w893910 (v905798 (L (q.out⁻¹).2)) m), dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => mul_div_assoc _ _ _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have := w535857 (fun e => pow_ne_zero k hi (congrFun e i)) fun q : Γ ⧸ Γ'.subgroupOf Γ => w132122 z0 (h _ (q.out⁻¹).2).1
      (pow_ne_zero p (w733844 cn (v905798 (L (q.out⁻¹).2)) m).1) k (h _ (q.out⁻¹).2).2.1 (h _ (q.out⁻¹).2).2.2
    refine w306998 ?_ (add_le_add c1 (mul_le_mul_of_nonneg_right c1 w277002))
    simpa only [Finset.sum_fn, v276258, pow_mul] using this

theorem v452872 (lv : w810138.w089537) (a2 : w810138.v011509) (w924829 : F.w311857) (cn : w731612) (w092225 : w388141) (mu : w926680.w224452) (w456816 : w926680.w015360) (up : w926680.w662510) (w791763 : w926680.w675701)
    (w415444 : U.w956685) (w845117 : w926680.w711017) (w244205 : w926680.w558388) (w345994 : w926680.w117873) : U.w449764 := by
  intro g
  obtain ⟨M₀, m0, H⟩ := w258983 (w258983 (lv g) (mu g)) (w258983 (w456816 g) (w258983 (w791763 g) (w415444 g)))
  refine ⟨M₀, m0, fun M M0 w269440 D₀ n q p b c₁ s₀ g₀ w277002 p0 w841755 => ?_⟩
  obtain ⟨⟨-, -, mu⟩, ⟨w130284, w456816⟩, w791763, w415444⟩ := H M M0 w269440
  choose w591178 w414245 using w768951
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => w591178 e).bddAbove
  obtain ⟨⟨w144888, up⟩, ⟨cd, w845117⟩, cs, w345994⟩ := And.intro (up n g q) (And.intro (w845117 D₀ s₀ n) (w345994 n))
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀, a, pb⟩ := w185353 M p (2 * b) n (Fintype.card (w810138.w613553 g)) c₁ w144888 cd cr cs w130284
  refine ⟨a, fun D ι r τ B 𝒥 Γ d k s hn w910061 w321856 t L w187344 sp fr => ?_⟩
  have d0 : 0 < 3 * d := by have := sp.1; omega
  obtain ⟨⟨⟨𝒯, lv⟩, -, mu'⟩, -⟩ := H (M * (3 * d)) (Nat.mul_pos M0 d0) (w269440.mul_right _)
  obtain ⟨w415444, so'⟩ := w415444 D r τ B q p b 𝒥 Γ B d w277002 p0 s w321856 t w841755 L sp
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s w910061.2.2.2.2.1 w321856 rfl (6 * (M * (3 * d)) ^ 2) (by positivity)
  obtain ⟨j, hj⟩ := w974367 (g := g) (M := M) d0
  obtain ⟨_, _, -, -, sg⟩ := w321856.w481399
  obtain ⟨C, C0, w962180⟩ := t.w225675
  have eq := t.eqv
  rw [J.w035235] at sg w962180 eq
  have h : w886607 D (Γ ⊓ Γ₁) p (2 * b) 𝒥 fun y => w810138.w814753 (M * (3 * d)) (τ y) := ⟨by omega, fun y m e =>
      (mul_pos C0 (pow_pos (sg y m).1.2.det_pos b)).ne (by rw [← w962180 y m, e]; simp), fun y m => (w415444 y m).elim fun _ a => a.2.2.1,
    (Set.sep_eq_self_iff_mem_true.2 fun _ _ => w889875 : D.v460018 ⊤ D.y₀ = D.X) ▸
      (w924829 D ⊤ _ ⟨w350410, fun _ _ _ _ => trivial, fun _ _ => w889875⟩).2.2.2.2.2.2.2.1,
    (w791763 D r τ B q p b 𝒥 s w321856 t).1 _ d0, fun γ a y m => by
      obtain ⟨δ, d1, d2⟩ := u γ a.2
      have cg : ∀ N c : ℕ, 6 * (M * (3 * d)) ^ 2 = N * c → w810138.w217070 N δ.1 1 := fun N c e i j =>
        (Int.natCast_dvd_natCast.2 ⟨c, e⟩).trans (d1 i j)
      obtain ⟨σ, -, e⟩ := ((a2 _ _ _ lv).1 δ).1 (mu' δ (cg _ 3 (by ring))) _ (sg y m).1
      refine ⟨σ, by rw [d2 y m, e], ?_⟩
      rw [w841755 δ σ _ (sg y m).1 (mu δ (cg _ (27 * d ^ 2) (by ring))) (funext fun i => by
        rw [← hj, e, Pi.smul_apply, hj, Pi.smul_apply])]
      exact eq γ (L.1 a.1) δ (cg _ (2 * (M * (3 * d)) ^ 2) (by ring)) (by simp) d2 y m⟩
  have hz : ∀ T y, w467740 D T y → w514042 D τ M b 𝒥 y ≠ 0 ∧ v413262 ((((B + T + 2) ^ c₁ + 3 * d + 2) ^ w130284 : ℕ)) (w810138.w814753 (M * (3 * d)) (τ y)) :=
    fun T y x => by
    obtain ⟨n0, w, w579066, w247127⟩ := fr 1 (one_mem _) T y x
    rw [w964983.P.v834731] at n0 w247127
    have n1 : w514042 D τ M b 𝒥 y ≠ 0 := fun z => n0 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)
    obtain ⟨v, w573381⟩ := IsAlgClosed.exists_pow_nat_eq (w * 𝒥 y) h.n0
    refine ⟨n1, ?_⟩
    have := (w456816 _ (sg y x.1.1).1 _ (3 * d) (by positivity) d0 ⟨fun z => n1 (funext fun i => by simp [w514042, z, w277002.ne']), v,
      fun z => mul_ne_zero w579066 (h.w271445 y x.1.1) (by rw [← w573381, z, zero_pow h.n0.ne']), fun i => w938261 (β := (B + T + 2) ^ c₁)
        (by rw [mul_pow, w573381, mul_assoc]; exact w247127 (.inl i)) h.n0 (by positivity)⟩).1
    exact_mod_cast this
  have w317680 : ∀ y i, w514042 D τ M b 𝒥 y i = 𝒥 y * w810138.w814753 (M * (3 * d)) (τ y) (j i) ^ (2 * b) := fun y i => by rw [hj, w514042]
  have w380176 : Fintype.card (w810138.w529675 g (M * (3 * d))) = (M * (3 * d)) ^ Fintype.card (w810138.w613553 g) := by rw [Fintype.card_fun, Fintype.card_fin]
  unfold v514832 at fr
  unfold w328365
  rw [J.w035235]
  generalize w514042 D τ M b 𝒥 = θ at hz w317680 fr ⊢
  obtain ⟨z, e⟩ : ∃ z : w295602 D.n ℝ → _, ∀ y, w810138.w814753 (M * (3 * d)) (τ y) = z y := ⟨_, fun _ => rfl⟩
  simp only [e] at h hz w317680 w415444 so'
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  obtain ⟨p1, p2, w042049, w182631, w682313, w734003, w868376, w849435, w268965, w109661, p11⟩ := pb W (by omega)
  have en : v426578 D ≤ n := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans hn
  have hc : w591178 (v426578 D) ≤ cr := hr ⟨⟨_, Nat.lt_succ_of_le en⟩, rfl⟩
  have w371869 : d ≤ W := by omega
  have L₂ : w816164 D (Γ ⊓ Γ₁) (W ^ a₁) := ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L₁.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (le_trans (Nat.mul_le_mul (L.2.2.trans (by omega)) (L₁.2.2.trans (Nat.pow_le_pow_left (by
      have : 6 * (M * (3 * d)) ^ 2 ≤ 6 * (M * (3 * W)) ^ 2 := by gcongr
      omega) _))) p1)⟩
  have w942729 : ∀ Q ≤ W ^ a₄, w943200 D.X 1 z (v426578 D) (W ^ a₂) Q (W ^ a₆ : ℕ) := fun Q hQ => h.w942729 (S := {y | w467740 D (W ^ a₅) y})
    (fun j N f f1 f2 => (w845117 D ι B _ _ _ N f s hn w910061 L₂ f1 f2).trans (le_trans (by
      rw [mul_assoc _ (p ^ n)]
      refine Nat.mul_le_mul (by gcongr; omega) ((Nat.pow_le_pow_left (show _ ≤ p * (j + 1) by rw [mul_add]; omega) _).trans ?_)
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p0 en)) (Nat.mul_le_mul_right _ p2)))
    (fun y x => ⟨x.1.1, w306998 (hz _ y x).2 (Nat.cast_le.2 (le_trans (by
      have : B + W ^ a₅ + 2 ≤ W + W ^ a₅ := by omega
      gcongr) w734003))⟩)
    fun j l f f1 f2 => w345994 D B hn s w910061.2.2.2.2.1 _ _ _ f L₂ f1 fun y x => f2 y (w569026.w708367.w871686 x (le_trans
      (Nat.pow_le_pow_left (by have := Nat.mul_le_mul_left p (l.trans hQ); omega) _) w682313))
  have w358612 := (Nat.pow_le_pow_right (by omega) hc).trans w042049
  obtain ⟨δ, m, 𝒟, e1, e2, w694113⟩ := w414245 (v426578 D) _ _ D.X z _ _ (Nat.cast_nonneg _) (w942729 _ (by omega)) w415444
  have w930011 : δ ≤ W ^ a₃ := by omega
  have w535527 : k ≤ W := by omega
  have w525533 : Fintype.card (w810138.w529675 g (M * (3 * d))) ≤ W ^ a₇ := w380176 ▸ le_trans (by gcongr) w868376
  obtain ⟨N, n1, ψ, r1, r2, w080042⟩ := h.gen (k := k) (ρ := W ^ a₉) (β := (W ^ a₈ : ℕ)) (β' := (W ^ a₀ : ℕ)) (w942729 _ le_rfl) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (le_trans (by gcongr) ((Nat.le_add_left _ _).trans w182631)) (fun j => (w292710 (w694113 j).1 (w694113 j).2.1).mono (by
      have := le_trans (Nat.add_le_add (Nat.mul_le_mul w525533 w930011) ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left w525533 _) _) _) _).trans (Nat.pow_le_pow_right (by omega) hc))) w849435
      exact_mod_cast this)) e2
    (le_trans (by gcongr <;> omega) w268965) (by exact_mod_cast (Nat.le_add_right _ _).trans w109661)
    (by exact_mod_cast (Nat.le_add_left _ _).trans w109661) fun f g φ => w244205 D _ _ _ _ f g φ s (J.w641148 g₀ w910061) L₂
  obtain ⟨φ, f1, f2⟩ := v105279 (z := θ) cn w092225 L.1 L₂ r1 fun f hf => by
    obtain ⟨w674330, i, P, Q, w399631, w514551, w532452, w760360⟩ := so' k f hf
    exact r2 f (w484330.1 hf).1 i Q w514551 w532452 fun j => (w694113 j).2.2 _ _ i P Q w674330 w399631 w514551 w532452 w760360
  refine ⟨N, hW ▸ n1.trans ((Nat.le_add_right _ _).trans p11), φ, f1, fun T y _ x => w306998 (f2 y x.1.1 _ _ (by positivity)
    (hz T y x).1 fun γ a => ⟨(hz T _ (w507632 (L.1 a) x)).1, ?_, fr γ a T y x⟩) (show ((W ^ a₁ : ℕ) + (W ^ a₁ : ℕ) * ((W ^ a₀ : ℕ) +
      (2 * b : ℕ) * (k + δ) * (((B + T + 2) ^ c₁ + 3 * d + 2) ^ w130284 : ℕ) + k * (B + T + 2) ^ c₁) : ℝ) ≤ _ from ?_)⟩
  · have x' := w507632 (L.1 a) x
    obtain ⟨-, w, w579066, w247127⟩ := w080042 _ x'.1.1 _ (hz T _ x').2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hz T _ x').1
    refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), w, w579066, ?_⟩
    rintro (i | i)
    exacts [by rw [Sum.elim_inl, w317680]; exact w247127 (.inl (j i)), w247127 (.inr i)]
  · have w844658 : W ≤ B + T + k + 2 := by omega
    have w486047 : B + T + 2 ≤ B + T + k + 2 := by omega
    have w108747 := w371869.trans w844658
    have w740591 := w535527.trans w844658
    have w248617 := w930011.trans (Nat.pow_le_pow_left w844658 a₃)
    exact_mod_cast le_trans (by gcongr)     ((Nat.le_add_left _ _).trans (pb (B + T + k + 2) (by omega)).2.2.2.2.2.2.2.2.2.2)

end w581521.w926680.w794653
