import P.M14754
import P.M24257
import P.M93851

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754 w581521.w234091 MvPolynomial
open v805736.w446365 (w844588 w253824)
open w810138.F (w357546)
open w581521.w964983 (v930430 w488775)
variable {D : w063846} {Γ Λ : Subgroup (w473129 D.n)} {k w : ℕ} {u f : w295602 D.n ℝ → ℂ} {V : Set (w295602 D.n ℝ)}

theorem w730606 (a : w403676 D Γ k u) (b : w403676 D Γ w f) : w403676 D Γ (k + w) (u * f) := fun γ g y m => by
  rw [Pi.mul_apply, a γ g y m, b γ g y m, pow_add, mul_mul_mul_comm]; rfl
variable (D Λ w V) in
def w131860 : Prop := V ⊆ D.X ∧ ∀ y ∈ D.X, y ∉ V → ∃ u ∈ D.w414667, w403676 D Λ w u ∧ u y ≠ 0 ∧ ∀ x ∈ V, u x = 0
variable (v : w579524)
include v
theorem v960169 (le : Λ ≤ D.w499190 1) (nm : ∀ γ ∈ D.w499190 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) {γ} (g : γ ∈ D.w499190 1) (m : u ∈ D.w414667)
    (l : w403676 D Λ w u) : ∃ f ∈ D.w414667, w403676 D Λ w f ∧ ∀ y ∈ D.X, f y = 0 ↔ u (v089970 γ y) = 0 := by
  have K := (v.nu D).2 _ le_rfl
  refine ⟨(fun y => u (v089970 γ y)) * (D.w825404 (v930430 D γ))⁻¹ ^ w, ?_, fun s a y b => ?_, fun y b =>
    mul_eq_zero.trans (or_iff_left (pow_ne_zero _ (inv_ne_zero (K.w833129 ⟨γ, g⟩ b))))⟩
  · obtain ⟨C, n, n0, hC⟩ := K.dec
    exact mul_mem (w112835 v.ho (v905798 v.lv g) m) (pow_mem (w807794 (k := 1) v.nu (w433509 ((v.ho D).1 _) fun y b => K.w833129 ⟨γ, g⟩ b)
      (w507898.2 ⟨max 1 C, fun y b => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem ⟨γ, g⟩ y b)
        rw [pow_one, ← K.w317477 ⟨γ, g⟩ y b, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.w833129 ⟨γ, g⟩ b))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem ⟨γ, g⟩ y b)))⟩)) w)
  · have e := l _ (nm γ g s a) _ (w893910 v.lv g b)
    have e1 : D.w825404 (v930430 D (γ * s)) y = D.w825404 (v930430 D γ) (v089970 s y) * D.w825404 (v930430 D s) y := (K.mul ⟨γ, g⟩ ⟨s, le a⟩ y b).2
    have e2 : D.w825404 (v930430 D (γ * s * γ⁻¹ * γ)) y = D.w825404 (v930430 D (γ * s * γ⁻¹)) (v089970 γ y) * D.w825404 (v930430 D γ) y :=
      (K.mul ⟨_, le (nm γ g s a)⟩ ⟨γ, g⟩ y b).2
    have n1 : D.w825404 (v930430 D γ) y ≠ 0 := K.w833129 ⟨γ, g⟩ b
    have w570428 : D.w825404 (v930430 D γ) (v089970 s y) ≠ 0 := K.w833129 ⟨γ, g⟩ (w893910 v.lv (le a) b)
    rw [inv_mul_cancel_right, e1] at e2
    rw [w963817, w303234, w963817, (eq_div_iff n1).2 e2.symm] at e
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, e, div_pow, mul_pow, inv_pow]
    field_simp
theorem w280791 (w962180 : w876214) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : w049370 D 3 Λ) (w : ℕ) :
    ∃ N, ∀ V, w131860 D Λ w V → v468098 D.X θ N (w059429 (D.w499190 3) V) := by
  classical
  obtain ⟨N, h⟩ := w962180 D 3 κ θ 𝒯 three_pos dvd_rfl B Λ w f
  obtain ⟨T, t, r⟩ := v302180 f.2
  refine ⟨N, fun V ⟨a, b⟩ => ⟨{P | P.IsHomogeneous N ∧ ∀ x ∈ w059429 (D.w499190 3) V, eval (θ x) P = 0}, fun _ => And.left,
    Subset.antisymm (fun x m => ⟨m.elim fun _ ⟨g, _, i, e⟩ => e ▸ w893910 v.lv g (a i), fun _ p => p.2 x m⟩)
      fun y m => by_contra fun n => ?_⟩⟩
  choose u u1 w780697 w991243 u4 using fun s : T => b _ (w893910 v.lv (t s s.2) m.1) fun z => n ⟨_, inv_mem (t s s.2), _, z, (w303234 _ y).symm⟩
  obtain ⟨P, p1, p2⟩ := h T u fun i => ⟨u1 i, w780697 i⟩
  have q : ∀ (a : T → ℂ) x, eval (θ x) (eval (C ∘ a) P) = eval a (map (eval (θ x)) P) := fun a x => by
    rw [map_eval]; exact congrArg (eval · _) (funext fun _ => eval_C _)
  obtain ⟨γ, g, o⟩ := w627425 v (u := fun y i => u i y) f w780697 m.1 ⊤ fun c _ => (p2 c y m.1).1 ((q c y).symm.trans (m.2 _ ⟨by
    rw [eval_eq']
    refine IsHomogeneous.sum _ _ _ fun d _ => (p1 d).mul (n := 0) ?_
    simpa only [map_prod, map_pow, Function.comp_apply] using isHomogeneous_C κ (∏ i, c i ^ d i), fun _ ⟨γ, g, x, i, e⟩ =>
      (q c _).trans ((p2 c _ (e ▸ w893910 v.lv g (a i))).2 ⟨_, inv_mem g, by simp [e, w303234, u4 _ x i]⟩)⟩))
  obtain ⟨β, i, s, j, rfl⟩ := r γ g
  have := o (Pi.single ⟨β, i⟩ 1) trivial
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, w963817,
    w780697 _ s j _ (w893910 v.lv (t β i) m.1)] at this
  exact mul_ne_zero (pow_ne_zero _ (((v.nu D).2 _ le_rfl).w833129 ⟨s, w648609 v.lv (v905798 v.lv (f.1 j))⟩
    (w893910 v.lv (t β i) m.1))) (w991243 ⟨β, i⟩) this

theorem v656763 (zp : w789668) (fb : w811979) (sc : w152561) (w321856 : w696546) (w962180 : w876214) (w685942 : w262357) (dg : w969794) (c2 : w316151) (w910061 : w465120)
    (S : w911996) (ar : v724242 D.L D.y₀ Γ) : v419420 D.L D.y₀ Γ := by
  have h := w441847 v ar
  refine ⟨fun V ⟨T, t, e⟩ => ?_, fun δ => ?_⟩
  · obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, w232148 D.L D.y₀ Γ k f},
      ∀ B, w012146 D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    refine ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨Λ, g1, w166225, le, w414664, nm, c, c', -, n, -⟩ := w537204 v.n1 v.w595371 v.p2 v.lv v.w959335 v.w899098 v.ho v.w603763 v.w357546 v.sp B ar
  have a := w441847 v (w365333 v.lv (Γ := Λ) ⟨le.trans g1, ⟨Subgroup.relIndex_ne_zero_trans c.fin.index_ne_zero
    ((v.w899098 D).1 3 three_pos).2.index_ne_zero⟩⟩)
  have mv : ∀ S, w733592 D.L D.y₀ Λ S → ∀ γ ∈ D.w499190 1, w733592 D.L D.y₀ Λ (v089970 γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := w459572 v.lv g a
    exact ⟨U', a', e ▸ b.image _, (w992061 nm g _).trans (congrArg _ e)⟩
  obtain ⟨k₀, w450000, w338389⟩ := B.full
  obtain ⟨N, hN⟩ := w280791 v w962180 B ⟨w414664, c.fin⟩ (k₀ * δ)
  obtain ⟨C, hC⟩ := sc _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (w312980 v zp fb B) N
  obtain ⟨C', up⟩ := (w321856 _ _ _ _ _ _ _ _ D.w060384 c n (fun S h γ => mv S h _ (w166225 γ.2))
    (fun S => by simpa only [w415444] using w927567 w414664 S) (a.snd v)).2 C
  have w219224 : ∀ V ∈ {V | w131860 D Λ (k₀ * δ) V}, w810138.F.v556251 D.X (w296653 D Λ) V ∧ (∀ γ : D.w499190 3, w131860 D Λ (k₀ * δ) (v089970 γ.1 '' V)) ∧
      ∀ V' ∈ {V | w131860 D Λ (k₀ * δ) V}, w131860 D Λ (k₀ * δ) (V ∩ V') := fun V b => ⟨(a.cl V).2 ⟨w844588.2 ⟨b.1, fun y i j =>
      (b.2 y i j).imp fun _ z => ⟨z.1, z.2.2⟩⟩, w341202.2 fun γ g x i => by_contra fun j =>
      let ⟨_, _, w780697, w991243, u4⟩ := b.2 _ (w893910 v.lv (w414664 g) (b.1 i)) j
      w991243 ((w780697 γ g x (b.1 i)).trans (mul_eq_zero_of_right _ (u4 x i)))⟩,
    fun γ => ⟨forall_mem_image.2 fun x i => w893910 v.lv γ.2 (b.1 i), fun y i j => by
      obtain ⟨u, u1, w780697, w991243, u4⟩ := b.2 _ (w893910 v.lv γ⁻¹.2 i) fun z => j ⟨_, z, w303234 γ.1⁻¹ y⟩
      obtain ⟨f, f1, f2, w207706⟩ := v960169 v a.g1 nm (w166225 γ⁻¹.2) u1 w780697
      exact ⟨f, f1, f2, mt (w207706 y i).1 w991243, forall_mem_image.2 fun x z => (w207706 _ (w893910 v.lv γ.2 (b.1 z))).2
        ((congrArg u (w303234 γ.1 x)).trans (u4 x z))⟩⟩,
    fun V' b' => ⟨inter_subset_left.trans b.1, fun y i j => (not_and_or.1 j).elim
      (fun j => (b.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.1⟩)
      fun j => (b'.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.2⟩⟩⟩
  replace up := up _ fun V b => ⟨(w219224 V b).1, (w219224 V b).2.1, (w219224 V b).2.2, (w415444 _ V).symm ▸ hC _ (hN V b)⟩
  obtain ⟨N', dg⟩ := dg _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (w312980 v zp fb B) N
  obtain ⟨-, u1, w780697, -⟩ := c2 _ _ _ _ _ _ _ _ D.w060384 c n (fun S h γ => mv S h _ (w166225 γ.2))
    (fun S => by simpa only [w415444] using w927567 w414664 S) (a.snd v)
  obtain ⟨w991243, -, -, u4⟩ := c2 _ _ _ _ _ _ _ _ (w733592 D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2))
    (fun S => by simpa only [w415444] using w927567 le S) (a.snd v)
  have := c'.fin
  choose b w910061 using w910061 D Γ _ _ _ ar B N' (Γ ⧸ Λ.subgroupOf Γ) fun q => q.out
  obtain ⟨C₁, c1⟩ := (finite_range b).bddAbove
  obtain ⟨F, d1, d2, d3⟩ := w685942 D
  refine ⟨C' + C₁, fun V ⟨T, t, e⟩ => ?_⟩
  have cl : w810138.F.v556251 D.X (w296653 D Γ) V := h.e ▸ ⟨T, fun f i => (t f i).imp fun _ => And.right, e⟩
  have w392221 : w131860 D Λ (k₀ * δ) V := ⟨fun _ i => (e.le i).1, fun y i j => by
      obtain ⟨f, f1, G, f2, w207706⟩ : ∃ f ∈ T, ∃ G, w012146 D.L D.y₀ y G ∧ f G ≠ 0 := by
        by_contra! z
        exact j (e.ge ⟨i, z⟩)
      obtain ⟨k, l, b⟩ := t f f1
      obtain ⟨w747348, w583709, w462446⟩ := (d3 Γ g1 k).1 f b
      obtain ⟨s, -, q⟩ := d2 y G f2
      obtain ⟨r, p⟩ := Function.ne_iff.1 (B.model.ne y i)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨x1, w838305⟩ := (w338389 m fun x => (S.C D).θ 3 x r ^ m).2 ⟨_, isHomogeneous_X_pow r m, by simp⟩
      exact ⟨_, mul_mem (pow_mem (w807794 v.nu w747348 w462446) k₀) (show _ ∈ w457948 D from x1), mul_add k₀ k m ▸ w730606
        (w540123 (fun γ g => w583709 γ (le g)) k₀) fun γ g => w838305 γ (w414664 g), mul_ne_zero
          (pow_ne_zero _ (right_ne_zero_of_mul (q Γ k f b ▸ w207706))) (pow_ne_zero _ p), fun x z => mul_eq_zero_of_left
            (pow_eq_zero_iff w450000.ne' |>.2 ((e.le z).2 f f1 _ (d1 x (e.le z).1))) _⟩⟩
  unfold w061664 w316019 dim v043199 w989219
  rw [h.e]
  refine ⟨(((w321856 _ _ _ _ _ _ _ _ (w733592 D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2)) (fun S => by
    simpa only [w415444] using w927567 le S) (a.snd v)).1 V cl).trans (up V w392221)).trans (Nat.cast_le.2 le_self_add), fun W w => ?_⟩
  obtain ⟨Y, y, rfl⟩ := w991243 V W cl w
  obtain ⟨V', i, j⟩ := u1 _ w219224 V w392221 Y y
  obtain ⟨Z, w617143, w020316⟩ := dg _ ((w415444 _ V').symm ▸ hN V' i) _ j
  have z : w810138.F.v556251 D.X (w357546 ((S.C D).θ 3)) Z := let ⟨T, a, e⟩ := w617143; ⟨(fun P x => eval ((S.C D).θ 3 x) P) '' T,
    forall_mem_image.2 fun P m => ⟨N', P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, o⟩ := u4 Z Y ((c.cl Z).1 z).1 (w780697 Z Y z y.1 w020316)
  obtain ⟨R, r1, r2⟩ := w910061 s Z w617143
  exact ⟨_, ⟨R, fun f m => (r1 f m).imp fun _ l => ⟨l.1.trans ((c1 ⟨s, rfl⟩).trans le_add_self), l.2⟩, (w415444 _ _).trans r2⟩, o⟩

end w581521.v405338
