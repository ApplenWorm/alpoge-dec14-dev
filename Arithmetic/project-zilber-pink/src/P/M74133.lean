import P.M21107
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w608183.Ab
open Matrix
open L (w954675 w656176 w229411)
open w692049 (w962158 w277309)
open W (w039537 v200799 v699051)
open w209888 (w816164 v523025 w426908 w407988 v593690 v208596 w647417 v594145 w711653 w782148 w399240)
open w964983 (w731612)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {M N d d' : ℕ} {x y : w295602 D.n ℝ} {U : w508236 D.n} {a g : w476069 D.n} {γ : w473129 D.n}
  {Ξ w264715 : Set (w295602 D.n ℝ)} {δ : w476069 D.n × w476069 D.n}
variable (cn : w731612)
include cn
variable (up : w782148) (w357546 : w399240) {w r Δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (E : v200799 D 3 w z Δ) (lv : w816164 D Γ M)
include up w357546 E lv
section
variable (n : D.w496948 U x) (pr : D.w457948 U x < w293545 D.L D.y₀) (dg : w407988 D (D.w499190 3) U x d)
include n pr dg
end
omit E lv
theorem w500848 [w399838.T.Sc] (fx : w581521.w209888.T.w711653) : w581521.w608183.T.w307487 := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | w314287
  · exact w892461 w278307 (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have w042049 : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ w409063 (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => w059429 (D.w499190 (3 * N ^ 2)) (D.v460018 (w647417 (v231836 (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.w668408 (w647417 (v231836 (δ i))) (x i) ∧ w407988 D (D.w499190 3) (w647417 (v231836 (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => v231836 (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨w213170 (h1 _ g t).1, (h1 _ g t).2, v.1⟩, w213170 (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (w912113 (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, v523025 D Γ {y | ∃ δ, w409063 δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ w039537 g⁻¹.1 '' D.v460018 (w647417 (v231836 δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := w312980 cn m w314287
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, w409063 δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (w213170 (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (w213170 (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine w892461 (w623366 ((t ×ˢ t).filter fun δ => w409063 δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ w039537 g⁻¹.1 '' D.v460018 (w647417 (v231836 δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have w962180 := L.w115923 (d2 0).1
    refine w892461 (w926195 cn up w357546 E lv w962180 (v397461 E.pos.1 (w213170 (h1 _ _ u₀).1) (h _ _ u₀).2.1 w962180 fun _ a => w308428.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨w213170 (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ w042049 (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, w223984, y2⟩ := v.2.ge ((w654492 f).2 ⟨m, f⟩)
    have := ((w654492 f).1 w223984).2.w391106 (w858857 γ)
    rw [w562879, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (w295602 D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ w409063 δ x ∧ (𝒢 δ).Nonempty) ∧
      w059429 (D.w499190 (3 * N ^ 2)) (D.v460018 (w647417 (v231836 δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 w838305 using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (w295602 D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((w838305 _ (v i)).symm.trans (e.trans (w838305 _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((w357546 D).1 _).w220534 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((w654492 (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine w892461 (w623366 fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : w409063 δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (w838305 _ v).le ⟨1, one_mem _, _, (w654492 (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (w964983.P.v834731 _).symm⟩
  have := ((w654492 f).1 b).2.w391106 (w858857 γ)
  rw [w562879, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, w912113 (dvd_mul_right _ _) a, rfl⟩, _,
    (w654492 this).2 ⟨w562879 γ x ▸ w893910 a m, f.w391106 _⟩, by rw [_root_.mul_inv_rev, w528135, w531089]⟩
end w581521.w608183.Ab
