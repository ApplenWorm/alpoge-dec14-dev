import P.M87165
import P.M59628
import P.M41213
import P.M42248

set_option autoImplicit false
noncomputable section
namespace w837530.v593690
open w581521 w175273 w175273.w892357 w175273.T MvPolynomial Filter Topology Metric
open w810138 (w478944 w750543)
open w228282 (w145791 w419489 co)

theorem w044465 {κ : Type} {Q : MvPolynomial κ ℂ} {k : ℕ} (h : Q.IsHomogeneous k) {x y : κ → ℂ} (p : w478944 x y) : eval x Q = 0 ↔ eval y Q = 0 := by
  obtain ⟨s, s0, rfl⟩ := p
  rw [w145791 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
section
variable {A κ : Type} (Y : Set A) (Θ : A → κ → ℂ) (δ : ℕ)
def w381933 (P : A → Prop) : Prop := ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ Q ∈ 𝒢, ∃ k ≤ δ, Q.IsHomogeneous k) ∧
  ∀ z ∈ Y, P z ↔ ∀ Q ∈ 𝒢, eval (Θ z) Q = 0
def w859874 (W : A → Prop) : Prop := ∃ (P : A → Prop) (ι : Type) (_ : Finite ι) (U : ι → A → Prop), w381933 Y Θ δ P ∧ (∀ k, w381933 Y Θ δ (U k)) ∧
  ∀ z ∈ Y, W z ↔ P z ∧ ∀ k, ¬ U k z
def w433119 (φ : A → A) : Prop := ∃ G : κ → MvPolynomial κ ℂ, (∀ i, (G i).IsHomogeneous 1) ∧
  ∀ z ∈ Y, φ z ∈ Y ∧ w478944 (Θ (φ z)) fun i => eval (Θ z) (G i)
variable {Y Θ δ} {P W : A → Prop} {φ : A → A} {z z' : A}
theorem w381933.all {ι : Type} {P : ι → A → Prop} (h : ∀ i, w381933 Y Θ δ (P i)) : w381933 Y Θ δ fun z => ∀ i, P i z := by
  choose 𝒢 a b using h
  exact ⟨⋃ i, 𝒢 i, fun Q m => let ⟨i, u⟩ := Set.mem_iUnion.1 m; a i Q u, fun z m => ⟨fun u Q v =>
    let ⟨i, v⟩ := Set.mem_iUnion.1 v; (b i z m).1 (u i) Q v, fun u i => (b i z m).2 fun Q v => u Q (Set.mem_iUnion.2 ⟨i, v⟩)⟩⟩
theorem w381933.congr (h : w381933 Y Θ δ P) (e : ∀ z ∈ Y, W z ↔ P z) : w381933 Y Θ δ W := h.imp fun _ u => ⟨u.1, fun z m => (e z m).trans (u.2 z m)⟩
theorem w381933.v477196 (h : w381933 Y Θ δ P) (m : z ∈ Y) (m' : z' ∈ Y) (p : w478944 (Θ z) (Θ z')) : P z ↔ P z' :=
  let ⟨_, a, b⟩ := h
  (b z m).trans ((forall₂_congr fun Q v => let ⟨_, _, u⟩ := a Q v; w044465 u p).trans (b z' m').symm)
theorem w381933.pull (h : w381933 Y Θ δ P) (l : w433119 Y Θ φ) : w381933 Y Θ δ fun z => P (φ z) := by
  obtain ⟨⟨𝒢, a, b⟩, G, g, m⟩ := And.intro h l
  refine ⟨bind₁ G '' 𝒢, Set.forall_mem_image.2 fun Q v => (a Q v).imp fun k u => ⟨u.1, by simpa using! u.2.aeval G g⟩, fun z o =>
    (b _ (m z o).1).trans (Iff.trans (forall₂_congr fun Q v => ?_) Set.forall_mem_image.symm)⟩
  obtain ⟨k, -, u⟩ := a Q v
  rw [w228282.w979088]
  exact w044465 u (m z o).2
theorem w381933.v036057 (h : w381933 Y Θ δ P) : w299695.w981314 Y Θ Set.univ δ {z ∈ Y | P z} :=
  h.imp fun _ u => ⟨fun Q v => ⟨u.1 Q v, fun _ => trivial⟩, Set.ext fun z => and_congr_right (u.2 z)⟩
theorem w381933.ev (h : w381933 Y Θ δ P) {x : ℂ → A} (o : w750543 fun t => Θ (x t)) (m : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ Y) (n : ¬ P (x 0)) :
    ∀ᶠ t in 𝓝 0, ¬ P (x t) := by
  obtain ⟨𝒢, -, b⟩ := h
  obtain ⟨Q, v, u⟩ : ∃ Q ∈ 𝒢, eval (Θ (x 0)) Q ≠ 0 := by simpa [b _ (m 0 (mem_ball_self one_pos))] using n
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, (w228282.N.w690205 o Q 0 (mem_ball_self one_pos)).continuousAt.eventually_ne u] with t t1 t2
  exact fun w => t2 ((b _ (m t t1)).1 w Q v)
theorem w859874.v477196 (h : w859874 Y Θ δ W) (m : z ∈ Y) (m' : z' ∈ Y) (p : w478944 (Θ z) (Θ z')) : W z ↔ W z' :=
  let ⟨_, _, _, _, a, b, c⟩ := h
  (c z m).trans ((and_congr (a.v477196 m m' p) (forall_congr' fun k => ((b k).v477196 m m' p).not)).trans (c z' m').symm)
theorem w859874.pull (h : w859874 Y Θ δ W) (l : w433119 Y Θ φ) : w859874 Y Θ δ fun z => W (φ z) :=
  let ⟨_, ι, i, _, a, b, c⟩ := h
  ⟨_, ι, i, _, a.pull l, fun k => (b k).pull l, fun z m => c _ (l.choose_spec.2 z m).1⟩
variable {α β : Type} {u : A → α → ℂ} {v : A → β → ℂ} (n : ∀ z ∈ Y, u z ≠ 0 ∧ v z ≠ 0) {p p' : MvPolynomial α ℂ} {k : ℕ}
  (h : p.IsHomogeneous k) (h' : p'.IsHomogeneous k) (l : k < δ)
include n h h' l
theorem v291750 (j j' : β) : w381933 Y (fun z => w504903 (u z) (v z)) δ fun z => eval (u z) p * v z j = eval (u z) p' * v z j' := by
  refine ⟨Set.range fun i : α × β => rename (·, i.2) p * X (i.1, j) - rename (·, i.2) p' * X (i.1, j'), Set.forall_mem_range.2 fun i =>
    ⟨k + 1, l, (h.rename_isHomogeneous.mul (isHomogeneous_X _ _)).sub (h'.rename_isHomogeneous.mul (isHomogeneous_X _ _))⟩, fun z m => ?_⟩
  have e : ∀ i : α × β, eval (w504903 (u z) (v z)) (rename (·, i.2) p * X (i.1, j) - rename (·, i.2) p' * X (i.1, j')) =
      v z i.2 ^ k * u z i.1 * (eval (u z) p * v z j - eval (u z) p' * v z j') := fun i => by
    have y : w504903 (u z) (v z) ∘ (·, i.2) = v z i.2 • u z := funext fun _ => mul_comm _ _
    simp only [map_sub, map_mul, eval_X, eval_rename, y, w145791 h, w145791 h', w504903]
    ring
  obtain ⟨⟨i, a⟩, i', b⟩ := And.intro (Function.ne_iff.1 (n z m).1) (Function.ne_iff.1 (n z m).2)
  simp only [Set.forall_mem_range, e]
  exact ⟨fun w i => by rw [w, sub_self, mul_zero], fun w => sub_eq_zero.1 ((mul_eq_zero.1 (w (i, i'))).resolve_left
    (mul_ne_zero (pow_ne_zero _ b) a))⟩
theorem w266178 : w381933 Y (fun z => w504903 (u z) (v z)) δ fun z => eval (u z) p = eval (u z) p' :=
  (w381933.all fun j => v291750 n h h' l j j).congr fun z m => ⟨fun w _ => by rw [w], fun w =>
    let ⟨j, b⟩ := Function.ne_iff.1 (n z m).2; mul_right_cancel₀ b (w j)⟩
end

variable {g r M : ℕ} {B : w892357 g} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {𝒯}
theorem v642264 (a : w481439) (x : w037870) (M0 : 0 < M) (h2 : 2 ∣ M) (hb : B.D.Base M θ 𝒯) {γ : w810138.w467740 (g + r)} (i : w419489 γ) {δ : w473129 B.D.n}
    (d : δ ∈ B.D.w499190 3) : w433119 (B.X r) (w228768 (co M) θ) (v481252 γ δ) := by
  obtain ⟨π, m, H⟩ := (w228282.w334846.v627290 a.G a.l a.b).w536674 M0 h2 i
  obtain ⟨G, g1, g2⟩ := w175273.M.v957874 x hb (inv_mem (w912113 x.lv _ (one_dvd 3) d))
  refine ⟨fun k => C (w810138.ex (m (k.1.1, π.symm k.1.2) / (4 * M))) * rename (((k.1.1, π.symm k.1.2), ·)) (G k.2),
    fun k => (g1 _).rename_isHomogeneous.C_mul _, fun z o => ⟨⟨w228282.w893910 a.G a.l i o.1, v568754.w893910 x.lv d o.2⟩, ?_⟩⟩
  obtain ⟨s, s0, e⟩ := H _ o.1
  obtain ⟨t, t0, e'⟩ := g2 _ (v568754.w893910 x.lv d o.2)
  rw [v568754.w303234] at e'
  refine ⟨t / s, div_ne_zero t0 s0, funext fun k => ?_⟩
  have e1 := e (k.1.1, π.symm k.1.2)
  have y : w228768 (co M) θ z ∘ (((k.1.1, π.symm k.1.2), ·)) = co M z.1 (k.1.1, π.symm k.1.2) • θ z.2 := rfl
  simp only [Equiv.apply_symm_apply] at e1
  rw [map_mul, eval_C, eval_rename, y, w145791 (g1 _), congrFun e' k.2]
  change _ * (_ * (t * _)) = t / s * (co M (w810138.v089970 γ.1 z.1) (k.1.1, k.1.2) * θ (v089970 δ z.2) k.2)
  rw [e1]
  field_simp

theorem v282031 (a : w481439) (x : w037870) (M0 : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (w810138.w467740 (g + r) × w473129 B.D.n),
    G.card ≤ (Fintype.card (w810138.w529675 g M)).factorial * (4 * M) ^ Fintype.card (w228282.w247873 g r M) * (M ^ B.D.n) ^ B.D.n ∧ ∀ γ, w419489 γ →
      ∀ δ ∈ B.D.w499190 3, ∃ t ∈ G, w419489 t.1 ∧ t.2 ∈ B.D.w499190 3 ∧ t.1⁻¹ * γ ∈ w228282.w457624 g r M ∧ t.2⁻¹ * δ ∈ B.D.w499190 M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Γ, g1, g2⟩ := (w228282.w334846.v627290 a.G a.l a.b).w601882 (g := g) (r := r) M0 h2
  choose! ρ r1 r2 using fun (t : Fin B.D.n → Fin B.D.n → ZMod M) (h : ∃ γ ∈ B.D.w499190 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  refine ⟨Γ ×ˢ Finset.univ.image ρ, (Finset.card_product _ _).trans_le (Nat.mul_le_mul g1 (Finset.card_image_le.trans (by simp))),
    fun γ i δ d => ?_⟩
  obtain ⟨γ', u1, w780697, w991243⟩ := g2 γ i
  obtain ⟨δ', v0, v1, v2⟩ : ∃ δ' ∈ Finset.univ.image ρ, δ' ∈ B.D.w499190 3 ∧
      δ'.1.map (Int.castRingHom (ZMod M)) = δ.1.map (Int.castRingHom (ZMod M)) :=
    ⟨_, Finset.mem_image_of_mem ρ (Finset.mem_univ _), r1 _ ⟨δ, d, rfl⟩, r2 _ ⟨δ, d, rfl⟩⟩
  refine ⟨(γ', δ'), Finset.mem_product.2 ⟨u1, v0⟩, w780697, v1, w991243,
    ((x.lv _ M).1 _).2 ⟨(((x.lv _ 3).1 _).1 (mul_mem (inv_mem v1) d)).1, fun p q => ?_⟩⟩
  have : (δ'⁻¹ * δ).1.map (Int.castRingHom (ZMod M)) = (1 : w427199 B.D.n ℤ).map (Int.castRingHom (ZMod M)) := by
    rw [Units.val_mul, Matrix.map_mul, ← v2, ← Matrix.map_mul, δ'.inv_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ this p q).symm
end w837530.v593690
