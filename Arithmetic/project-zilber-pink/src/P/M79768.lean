import P.M08344
import P.M20025
set_option autoImplicit false
noncomputable section

namespace w581521.w612598.Q
open Matrix Complex w581521.Z.v080436
open w692049 (w793557 v080436 v166931 v155653 w277309)
open W (w039537 v413262)
open w209888 (w271790 w518530 w806778)

def w568150 {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
def w524152 {R : Type} [CommSemiring R] (w P : R) : R := (1 + ((1 + w) * P + w)) * P + ((1 + w) * P + w)
open Classical in
def w715738 {D₀ D : w063846} (A : Finset (w271790 D₀ D)) (s t : Finset (w427199 D₀.n ℚ)) (u : w295602 D₀.n ℝ) : Finset (w295602 D.n ℝ) :=
  (A ×ˢ s ×ˢ t).image fun q => w039537 (q.1 * q.2.1 * q.2.2) u
theorem w241452 {D₀ D : w063846} {A : Finset (w271790 D₀ D)} {s t u b} :
    b ∈ w715738 A s t u ↔ ∃ α ∈ A, ∃ g ∈ s, ∃ g' ∈ t, w039537 (α * g * g') u = b := by
  classical
  exact Finset.mem_image.trans ⟨fun ⟨q, m, e⟩ => let ⟨a, c⟩ := Finset.mem_product.1 m
    ⟨_, a, _, (Finset.mem_product.1 c).1, _, (Finset.mem_product.1 c).2, e⟩, fun ⟨α, a, g, c, g', d, e⟩ =>
      ⟨(α, g, g'), Finset.mem_product.2 ⟨a, Finset.mem_product.2 ⟨c, d⟩⟩, e⟩⟩
theorem w788905 {D₀ D : w063846} (A : Finset (w271790 D₀ D)) (s t u) : (w715738 A s t u).card ≤ A.card * (s.card * t.card) := by
  classical
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_product])
theorem w006725 {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (w851666 : 2 ≤ U) (w847787 : 0 < J) (w450000 : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (w744651 : 0 ≤ T)
    (w575353 : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊w568150 c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * w568150 c U := by rw [w568150]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) w847787

theorem w740495 (S : w911996) : w873567.w720849 S := by
  intro w574703 aux w967231 w902406 pl lp cls w614456 D₀ cr n
  classical
  by_cases al : w851393 (S.C D₀)
  swap
  · exact ⟨0, fun _ X _ _ _ _ _ x _ _ _ _ _ _ _ _ _ _ _ _ w322294 => (al ⟨x, w322294.1.1, X, w869917 w322294.1.1 w322294.2.1⟩).elim⟩
  obtain ⟨c₁, w574703⟩ := w574703 D₀ cr al n
  obtain ⟨c₂, aux⟩ := aux n
  obtain ⟨c₃, lp⟩ := lp D₀ cr
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨w233500, -⟩, -⟩, -⟩ := cr
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ U : ℝ, 2 ≤ U → (4 * U ^ 2 + U + w524152 U (w568150 c₂ U + 1)) ^ c₂ ≤ U ^ e := by
    refine (w732845 ((4 * .X ^ 2 + .X + w524152 .X (w568150 c₂ .X + 1)) ^ c₂)).imp fun e h U q => le_of_eq_of_le ?_ (h U q)
    simp only [w524152, w568150, map_pow, map_add, map_mul, map_one, Polynomial.aeval_X,
      show Polynomial.aeval U (4 : Polynomial ℕ) = 4 from map_natCast _ 4,
      show Polynomial.aeval U (3 : Polynomial ℕ) = 3 from map_natCast _ 3]
  replace cls := cls D₀
  generalize 2 * D₀.n ^ 2 = a at cls
  refine ⟨(2 * a + 4 + 1) * (c₁ + a + c₃ + 1) * e, ?_⟩
  intro D X Γ M A 𝒢 k x y x' p p' v v' E Z d R s0 w457624 w322294 w978985 w254554 _ cp hX st st' w085426 w124419
  obtain ⟨w563522, w807418, lv, w468464, w234606, w053395, ι, Y₀, w269210, w369714, hA⟩ := id s0
  have w165078 : ∀ q, M.Coprime q → v080436 q (M ^ 3) := fun q c =>
    ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), c.pow_left 3⟩
  have w659460 := w165078 p (Nat.coprime_mul_iff_right.1 cp).1
  have w256362 := w165078 p' (Nat.coprime_mul_iff_right.1 cp).2
  have w465394 := w970450 st
  obtain ⟨w870515, ZX⟩ : (E : ℝ) ≤ X ∧ (Z : ℝ) ≤ X := by
    constructor <;> linarith [E.cast_nonneg (α := ℝ), Z.cast_nonneg (α := ℝ), p.cast_nonneg (α := ℝ), p'.cast_nonneg (α := ℝ)]
  obtain ⟨w800122, s₁, n₁, m₁, e₁⟩ := cls p E _ v.hp.1 w659460.2.2
  obtain ⟨-, s₂, n₂, m₂, e₂⟩ := cls p' E _ v'.hp.1 w256362.2.2
  have fin : ∀ Q : w295602 D.n ℝ → Prop, (∀ α ∈ A, ∃ g ∈ s₁, ∃ g' ∈ s₂, Q (w039537 (α * g * g') x')) →
      ∃ Ξ : Finset _, R ≤ Ξ.card ∧ w518530 D Γ Z Ξ ∧ ∀ b ∈ Ξ, Q b ∧ b ∈ w715738 A s₁ s₂ x' := fun Q h => by
    choose! g a g' a' q using h
    refine (w124419 (fun α => if α ∈ A then g α * g' α else 1 * 1) fun α => ?_).imp fun Ξ o => ⟨o.1, o.2.1, fun b m => ?_⟩
    · split_ifs with i
      exacts [w485342 (m₁ (a α i)) (m₂ (a' α i)), w485342 (w290344 w465394) (w290344 w465394)]
    · obtain ⟨α, i, rfl⟩ := o.2.2 b m
      rw [if_pos i, ← Matrix.mul_assoc]
      exact ⟨q α i, w241452.2 ⟨α, i, _, a α i, _, a' α i, rfl⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨α₀, a₀⟩
  · obtain ⟨Ξ, l, -, q⟩ := fin (fun _ => False) fun _ m => (Finset.notMem_empty _ m).elim
    rw [Finset.eq_empty_of_forall_notMem fun b m => (q b m).1, Finset.card_empty, Nat.le_zero] at l
    rw [l, Nat.cast_zero]
    positivity
  by_contra! w641148
  have w916375 : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (2 * a + 4 : ℕ) * X + 2 → j ≤ c₁ + a + c₃ + 1 →
      t ^ j ≤ (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) := fun t j t0 l l' => (pow_le_pow_left₀ t0 (l.trans (by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (w058720 w468464 (2 * a + 4)) (show 0 ≤ X by linarith)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans w468464)) l')
  rw [pow_mul, pow_mul] at w641148
  generalize (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) = U at w641148 w916375
  push_cast at w916375
  have w381392 : 0 ≤ a * X := by positivity
  have w637178 : X ≤ U := (pow_one X).symm.trans_le (w916375 X 1 (by linarith) (by linarith) (by omega))
  have w851666 := w468464.trans w637178
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨r, w, z, em, w846178, ch, w₁, w₂, lw, pb⟩ := w574703 D ι Y₀ w563522 w807418 w269210
  have w535036 : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (w916375 (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have w708880 := w535036 w (le_self_add.trans em.pos.2.2.2.2)
  have w560085 := w535036 r (le_add_self.trans em.pos.2.2.2.2)
  have w425896 := w535036 w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A, ∀ g ∈ w056596 D₀ p E (M ^ 3), w497977 ((S.C D₀).θ 3) z (α * g) w₁ w₂ U := fun α i g q => by
    obtain ⟨j, l, dg⟩ := q.2.1
    obtain ⟨w747348, w583709⟩ := w492764 (hA α i).1 lv.1 (hA α i).2.1 (w440266 q) dg
    obtain ⟨p1, p2, w042049, -, f, w182631, w682313, w734003⟩ := pb _ _ w747348 w583709 (mul_pos lv.1 dg.1)
    have := Real.log_natCast_nonneg (M * p ^ j)
    refine ⟨p1, p2, w042049, by linarith, f, w182631, w682313, fun i => w339806 (w734003 i) (w916375 _ _ (by positivity) ?_ (by omega)) fun _ _ => rfl⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 lv.1.ne') (Nat.cast_ne_zero.2 dg.1.ne')]
    linarith [(Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)]
  have w043532 : ∀ {q} {s t : Finset _} {u}, ↑s ⊆ w056596 D₀ p E (M ^ 3) → ↑t ⊆ w056596 D₀ q E (M ^ 3) → u ∈ D₀.X → ↑(w715738 A s t u) ⊆ D.X := fun a b c _ m => by
    obtain ⟨α, i, g, j, g', l, rfl⟩ := w241452.1 m
    rw [w528135]
    exact (pb α i g (a j)).1.2 _ ((b l).1.2 _ c)
  have w802905 : ↑({1} : Finset (w427199 D₀.n ℚ)) ⊆ w056596 D₀ p E (M ^ 3) := fun g m => Finset.mem_singleton.1 m ▸ w290344 w465394
  obtain ⟨Ξ, w844941, i0, w674330, w399631, w646064⟩ : ∃ Ξ : Finset _, ↑Ξ ⊆ D.X ∧ A.image (w039537 · x) ⊆ Ξ ∧ w715738 A {1} s₁ y ⊆ Ξ ∧ w715738 A s₁ s₂ x' ⊆ Ξ ∧
      Real.log (1 + Ξ.card) ≤ (2 * a + 3 : ℕ) * X := ⟨A.image (w039537 · x) ∪ w715738 A {1} s₁ y ∪ w715738 A s₁ s₂ x', fun b m =>
    (Finset.mem_union.1 m).elim (fun m => (Finset.mem_union.1 m).elim (fun m => let ⟨α, i, e⟩ := Finset.mem_image.1 m
      e ▸ (hA α i).1.2.2.2.1 x w322294.1.1) fun m => w043532 w802905 m₁ w978985.1.1 m) fun m => w043532 m₁ m₂ w254554.1.1 m,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right, w225107 w468464 w053395 w870515 n₁ n₂ ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (w788905 _ _ _ _))) (w788905 _ _ _ _)))⟩
  obtain ⟨s, 𝔇, β, h, w130284, wr⟩ := ch Ξ w844941
  have w702372 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  push_cast at w646064
  replace w130284 := w961937 w130284 (w916375 _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := w917843 w130284
  have hp : ∀ b ∈ A.image (w039537 · x), v413262 (4 * U ^ 2) (s b) := fun b m => by
    obtain ⟨α, i, rfl⟩ := Finset.mem_image.1 m
    have := (pl _ _ _ _ _ _ _ _ _ _ (pb α i 1 (w290344 w465394))).1 x w322294.1.1 X (by linarith)
    rw [Matrix.mul_one] at this
    exact w306998 (hs _ (w844941 (i0 m)) _ (this (w848586 em (w844941 (i0 m))) (w869917 w322294.1.1 w322294.2.1)))
      (by nlinarith [mul_le_mul w425896 w637178 (by linarith) (by linarith)])
  obtain ⟨K, K0, F, w461042, w012489, w278090, w107538, -⟩ := aux D Γ M w Ξ (4 * U ^ 2) s 𝔇 β h w807418 ⟨⟨r, _, z, (w535036 _ le_rfl).trans UY, em, w846178,
    w961937 w130284 UY⟩, wr, lv, by linarith, by linarith, w844941, _, i0 (Finset.mem_image_of_mem _ a₀),
      hp _ (Finset.mem_image_of_mem _ a₀)⟩ _ i0 (w715738 A s₁ s₂ x') d Z R (w524152 w (⌊w568150 c₂ U⌋₊ + 1)) 0 hp
    (w085426.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b
      ((Finset.mem_image.1 m).imp fun _ e => ⟨e.1, e.2.symm⟩)⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ w568150 c₂ U by rw [w568150]; positivity)
        have := ZX.trans w637178
        have : 0 ≤ w568150 c₂ U := by rw [w568150]; positivity
        simp only [w524152]
        push_cast
        gcongr) (he U w851666)) d.cast_nonneg) w641148)
  have w541791 : ∀ α ∈ A, ∀ δ ∈ D₀.w499190 (M ^ 3), ∃ γ ∈ Γ, ∀ (g : w427199 D₀.n ℚ) u, w039537 (α * (w277309 δ.1 * g)) u = v089970 γ (w039537 (α * g) u) :=
    fun α i δ q => ((w967231 D₀ D n X Γ M A w233500 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun g u => by
      rw [← Matrix.mul_assoc, o.2, Matrix.mul_assoc, w528135, w341227]⟩
  have w257478 := (w902406 D).2.2 Γ lv.2.2.2 _ F w461042
  have w411932 : ∀ {q} (u : w793557 q) (t₀ t₁ : Finset (w427199 D₀.n ℚ)) u₀ u₁ (j : ℕ), v080436 q (M ^ 3) → w806778 S M 𝒢 k X u₀ → w806778 S M 𝒢 k X u₁ →
      v155653 (S.C D₀) u E (M ^ 3) u₀ u₁ → ↑t₀ ⊆ w056596 D₀ p E (M ^ 3) → t₀.card ≤ E ^ a → (∀ g ∈ t₀, ∀ γ ∈ D₀.w499190 3,
        ∃ δ ∈ D₀.w499190 (M ^ 3), ∃ g' ∈ t₀, w277309 γ.1 * g * w277309 γ⁻¹.1 = w277309 δ.1 * g') →
      (∀ g ∈ w056596 D₀ q E (M ^ 3), ∃ δ ∈ D₀.w499190 (M ^ 3), ∃ g' ∈ t₁, g = w277309 δ.1 * g') → w715738 A t₀ t₁ u₁ ⊆ Ξ →
      (∀ α ∈ A, ∃ g ∈ t₀, v166931 D F (w039537 (α * g) u₀) ((K + j) * (⌊w568150 c₂ U⌋₊ + 1) + j)) →
      ∀ α ∈ A, ∃ g ∈ t₀, ∃ g' ∈ t₁, v166931 D F (w039537 (α * g * g') u₁) j := by
    intro q u t₀ t₁ u₀ u₁ j lq p0 p1 st m0 n0 w391106 w460362 sub o α i
    by_contra! no
    obtain ⟨k', G, w265582, w605166, w327731, w043592, w276529⟩ := w107538 j (w715738 {α} t₀ t₁ u₁) (fun b m => let ⟨_, a, c⟩ := w241452.1 m
      sub (w241452.2 ⟨_, Finset.mem_singleton.1 a ▸ i, c⟩)) fun b m => by
        obtain ⟨_, a, g, c, g', c', rfl⟩ := w241452.1 m
        exact Finset.mem_singleton.1 a ▸ no g c g' c'
    choose! ψ h1 h2 h3 using fun g (m : g ∈ t₀) => (pl _ _ _ _ _ _ _ _ _ _ (pb α i g (m0 m))).2 _ _ G w605166.1.1
      ((w614456 _ _ _ _ _ _ _ _ _ _ z one_pos w327731).1 sz)
    obtain ⟨g, c, l, z0⟩ := lp (2 * X) _ _ k u₀ u₁ q u E _ _ ((K + j) * (⌊w568150 c₂ U⌋₊ + 1)) (fun l => ψ (t₀.equivFin.symm l)) lq
      p0.1 p1.1 ⟨by linarith, p1.2.1.2.imp fun _ a => ⟨a.1, fun i => ⟨(a.2 i).1, W.w249835.mono (a.2 i).2 (by linarith)⟩⟩⟩
      (by linarith [p1.2.2.1]) (by positivity) st (fun l => ⟨h1 _ (Subtype.prop _), h2 _ (Subtype.prop _)⟩)
      (fun γ c t t' g1 g2 cg => by
        obtain ⟨_, -, w136914⟩ := (S.C D₀).inv _ _ _ _ g1.choose_spec.2
        obtain ⟨β, b, γ', c', e⟩ := w457624 γ c (w583846 lq.1 𝒢 (w136914 _ lq.1) cg (p1.2.2.2 t g1) (p0.2.2.2 t' g2)) α i
        obtain ⟨g, m, o⟩ := o β b
        obtain ⟨δ, c1, g', m', e'⟩ := w391106 g m γ c
        obtain ⟨γ₁, c2, e1⟩ := w541791 α i δ c1
        have w125775 := (pb α i g' (m0 m')).1.2 _ (w308752 c p0.1.1)
        refine ⟨t₀.equivFin ⟨g', m'⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        refine (h3 g' m' _ (w308752 c p0.1.1)).2 _ (w276529 _ w125775 _ ((w257478 γ₁ c2 _ w125775 _).1 ?_))
        have := (w257478 γ' c' _ ((pb β b g (m0 m)).1.2 _ p0.1.1) _).2 o
        change v166931 D F (v089970 γ₁ (w039537 (α * g') _)) _
        change v166931 D F (v089970 γ' (w039537 (β * g) _)) _ at this
        rwa [← e1, ← e', ← w341227, ← w528135, Matrix.mul_assoc, Matrix.mul_assoc, w745033, Matrix.mul_one, ← Matrix.mul_assoc, e,
          Matrix.mul_assoc, w528135, w341227]) (by
        push_cast
        simp only [mul_one]
        exact w006725 w851666 (by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg (by positivity) r.cast_nonneg
          ((Nat.cast_le.2 n0).trans ((Nat.cast_pow _ _).trans_le (w916375 _ _ E.cast_nonneg (by linarith) (by omega)))) w265582
          (w535036 w₁ (le_self_add.trans lw)) w425896 (w916375 _ _ (by positivity) (by linarith) (by omega)) w560085)
    generalize t₀.equivFin.symm l = g₀ at z0
    obtain ⟨g₀, m⟩ := g₀
    replace z0 := (h3 g₀ m _ (c.1.2 _ p1.1.1)).1 z0
    obtain ⟨δ, c1, g₁, m1, rfl⟩ := w460362 g c
    obtain ⟨δ', c2, g', m', e'⟩ := w391106 g₀ m δ⁻¹ (w234091.w912113 lq.2.1 (inv_mem c1))
    obtain ⟨γ, w915672, e1⟩ := w541791 α i _ (mul_mem c1 c2)
    have mm := w241452.2 ⟨α, Finset.mem_singleton_self α, g', m', g₁, m1, rfl (a := w039537 (α * g' * g₁) u₁)⟩
    have e2 : w039537 (α * g₀) (w039537 (w277309 δ.1 * g₁) u₁) = v089970 γ (w039537 (α * g' * g₁) u₁) := by
      rw [w528135 (α * g'), ← e1, w418333, Matrix.mul_assoc, ← e', inv_inv, ← Matrix.mul_assoc (w277309 δ.1),
        ← Matrix.mul_assoc (w277309 δ.1), show w277309 δ.1 * w277309 δ⁻¹.1 = 1 from w658983 δ, Matrix.one_mul, w528135 (w277309 δ.1), ← w528135,
        Matrix.mul_assoc]
    have := w605166.2 γ⁻¹ (inv_mem w915672) _ (w308752 (lv.2.2.2 w915672) (w844941 (sub (w241452.2 ⟨α, i, g', m', g₁, m1, rfl⟩))))
    rw [w234091.w303234, ← e2, show G (w039537 (α * g₀) (w039537 (w277309 δ.1 * g₁) u₁)) = 0 from z0, mul_zero] at this
    exact w043592 _ mm this
  obtain ⟨w264715, l, fr, q⟩ := fin (v166931 D F · (w * K)) (w411932 v' s₁ s₂ y x' _ w256362 w978985 w254554 st' m₁ n₁
    (fun g m γ c => e₁ _ (w800122 g (m₁ m) γ c).1) e₂ w399631 fun α i => by
      obtain ⟨_, m, o⟩ := w411932 v {1} s₁ x y ((K + w * K) * (⌊w568150 c₂ U⌋₊ + 1) + w * K) w659460 w322294 w978985 st w802905 (Nat.one_le_pow _ _ w465394)
        (fun g m γ _ => ⟨1, one_mem _, g, m, by
          rw [Finset.mem_singleton.1 m, Matrix.mul_one, ← w418333, mul_inv_cancel, Matrix.mul_one]⟩) e₁ w674330
        (fun α i => ⟨1, Finset.mem_singleton_self _, by
          rw [Matrix.mul_one]
          exact (congrArg _ (by rw [w524152]; ring)).mp (w012489 _ (Finset.mem_image_of_mem _ i))⟩) α i
      rwa [Finset.mem_singleton.1 m, Matrix.mul_one] at o)
  obtain ⟨b, m, o⟩ := w278090 w264715 (fun b m => ⟨1, one_mem _, b, (q b m).2, (w964983.P.v834731 b).symm⟩) l fr
  exact o (q b m).1

end w581521.w612598.Q
