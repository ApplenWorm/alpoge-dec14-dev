import P.M00159
import P.M73714
import P.M10256
import P.M11771
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w399838.B.w226393
open Set MvPolynomial v805736.Top
open v805736.w473844 (w278335)
open w299695 (w042895 w350593)
open w299695.U (Sub w348806 v080436)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open w810138
variable {g M b b' : ℕ} {Y : Set (w300491 g)}
theorem w111704 {κ : Type} {P : MvPolynomial κ ℂ} (l : b ≤ b') (h : w042895 univ b P) : w042895 univ b' P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem w281881 (l : b ≤ b') (h : w350593 univ M b Y) : w350593 univ M b' Y := h.imp fun _ k => ⟨fun P m => w111704 l (k.1 P m), k.2⟩
theorem w744083 (h : w350593 univ M b Y) {Θ} (t : w042895 univ b Θ) : w350593 univ M b {σ ∈ Y | eval (w814753 M σ) Θ = 0} := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨insert Θ 𝒢, forall_mem_insert.2 ⟨t, a⟩, Set.ext fun σ => ⟨fun m => ⟨m.1.1, forall_mem_insert.2 ⟨m.2, m.1.2⟩⟩,
    fun m => ⟨⟨m.1, fun P u => m.2 P (.inr u)⟩, m.2 Θ (.inl rfl)⟩⟩⟩
theorem w666083 (h : w350593 univ M b Y) : v556251 (w500648 M) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (w814753 M τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem w079268 (no : F.w937705 (w499241 g) (w500648 M)) (h : v556251 (w500648 M) Y) : ∃ b, w350593 univ M b Y := by
  obtain ⟨s, k⟩ := w278335.1 h
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, w350593 univ M b Z) ∧ Y ⊆ Z} ⟨w499241 g, ⟨0, ∅, by simp, by simp⟩, s⟩
    fun Z z => z.1.elim fun _ => w666083
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, P, p, q, rfl⟩, v, w⟩ := k σ ((w278335.1 (w666083 c)).1 u) n
  exact v (m ⟨⟨_, w744083 (w281881 (le_max_left b e) c) ⟨⟨e, le_max_right b e, p⟩, q⟩⟩, fun x y => ⟨l y, w x y⟩⟩ (sep_subset _ _) u).2
theorem w415444 (w079641 : v972529) (E : Set (w300491 g)) : E ⊆ w059429 (w006465 g M) E := fun x u => ⟨1, one_mem _, x, u, (w115685 w079641 x).symm⟩

theorem w730706 (f : w299695.w409063) (alg : w773193) : w980537 := fun g M a C S V L _ le w312980 s c l o => by
  obtain ⟨-, w570428, w074350, w809400, w888237⟩ := f.w398042 _ _ _ (f.w602140 _ _ _ _ _ (f.w505413 g M _ L.1)).1
  have d : dim (w500648 M) S < g ^ 2 + 2 := by
    obtain ⟨τ, t⟩ := s.2.1
    have u := (w278335.1 s.1).1
    obtain ⟨-, -, 𝔰, a, b, e⟩ := (f.w978231 g τ).2.2.2 (u t)
    obtain ⟨n, w, -⟩ := (f.w978231 g τ).2.1 𝔰 a
    refine ((w809400 _ _ (u.trans ((b.symm.trans w).le.trans (w415444 f.w586532 _)))).trans_eq (((alg g M _ L.1).1 𝔰 τ n).2.trans e)).trans_lt
      (Nat.div_lt_of_lt_mul ?_)
    nlinarith [Nat.le_mul_self g]
  obtain ⟨t1, t2, w823203⟩ := v454483 (O := fun Z => {W | w348806 M Z W}) (T := fun Y => {W | w348806 M V W ∧ W ⊆ Y}) (P := fun Y => Sub M Y ∧ Y ⊆ S)
    (w873598 := w350593 univ M) (r := dim (w500648 M)) (a := a) le w281881 w312980 (fun b Y u p y => (em (Y ⊆ V)).imp (fun v W w => ⟨w.1.1, w.2, fun W' i j k => w.1.2.2 W' i j (k.trans v)⟩)
      fun v => by
        obtain ⟨Θ, t, ⟨σ, m, n⟩, z⟩ := o.2 Y p.1 p.2 v
        have k := w744083 y (w111704 u t)
        refine ⟨_, k, fun W w => have i := w.2.1.trans (sep_subset _ _)
          ⟨⟨w.1, i.trans p.2⟩, (w888237 W w.1).2 Y p.1 ⟨i, fun j => n (w.2.1 (j m)).2⟩⟩, fun W w => ?_⟩
        obtain ⟨q, e⟩ := w570428 _ (w666083 k)
        obtain ⟨Z, i, j⟩ := (w074350 _ q fun _ h => h.1.1.1).2 W w.1.1 fun x h => e.le ⟨w.2 h, z x ⟨w.2 h, w.1.2.1 h⟩⟩
        exact mem_biUnion (show w348806 M _ Z from ⟨i.1.1, i.1.2, fun W' r s t => absurd (i.2 ⟨r, t⟩ s.1) s.2⟩) ⟨w.1, j⟩)
    _ a S le_rfl ⟨s, subset_rfl⟩ c d
  have e : {W | w348806 M V W} ⊆ {W | w348806 M V W ∧ W ⊆ S} := fun W w => ⟨w, w.2.1.trans l⟩
  exact ⟨t1.subset e, (ncard_le_ncard e t1).trans t2, fun W w => w281881 (Nat.le_self_pow (by simp) _) (w823203 W (e w))⟩

theorem w573453 (f : w299695.w409063) (w285968 : w129794) (w331580 : w410663) (L : v080436 g M) {𝔥 : Lie g} {τ} (h : w668408 𝔥 τ) (t1 : w733592 (w006465 g M) Y)
    (t2 : Y ⊆ w059429 (w006465 g M) (v232593 𝔥)) : ∃ 𝔨 ≤ 𝔥, (v232593 𝔨).Nonempty ∧ Y = w059429 (w006465 g M) (v232593 𝔨) := by
  have w079641 := f.w586532
  obtain ⟨w962180, w121947, -, ad, -⟩ := (f.w978231 g τ).2.1 𝔥 h
  obtain ⟨𝔨, x, w456038, rfl⟩ := ((f.w777933 g M _ L.1).1 Y).1 t1
  obtain ⟨s, s1, s2⟩ := ((w331580 g 𝔥 τ w962180).2 (w006465 g M)).2 𝔨 x ((f.w978231 g x).2.1 𝔨 w456038).1 (w121947 ▸ (w415444 w079641 _).trans t2)
  obtain ⟨c1, -, c2⟩ := f.w888149 g _ ((w079641 g).2.1 s⁻¹).1
  obtain ⟨w395336, c⟩ := c1 𝔨
  obtain ⟨-, -, w747348, w583709, -⟩ := (c2 𝔨 w395336 c).2.2 x w456038.1
  obtain ⟨-, w462446, -, w810668, -⟩ := (f.w978231 g _).2.1 w395336 (w747348 w456038)
  rw [← w462446, ← _root_.funext ((w079641 g).1 (s⁻¹).1)] at w583709
  rw [← w121947] at s2
  have w355749 : v232593 (w395336 ⊓ 𝔥) = v232593 w395336 := (w339806 inf_le_left).antisymm fun y u => by
    obtain ⟨m1, w066881⟩ := (w285968 g).2.2.2.2 y u.1
    refine w339806 (le_inf (w066881 _ ((w810668 y).1 u).2.2) (w066881 _ ((ad y).1 ?_).2.2)) ((((f.w978231 g y).2.1 _ m1).2.2.2.1 y).2 m1)
    obtain ⟨z, w617143, rfl⟩ := w583709.superset u
    obtain ⟨z', w020316, rfl⟩ := s2 w617143
    rwa [w303234 w079641 s w020316.1]
  refine ⟨w395336 ⊓ 𝔥, inf_le_right, w355749.symm ▸ ⟨_, (w810668 _).2 (w747348 w456038)⟩, w355749.symm ▸ Subset.antisymm
    (fun _ ⟨t, t1, y, w223984, e⟩ => ⟨t * s, mul_mem t1 s1, _, w583709.subset ⟨y, w223984, rfl⟩, by
      rw [← w108821 w079641 _ _ w223984.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, w223984, e⟩ => ?_⟩
  obtain ⟨z, w617143, rfl⟩ := w583709.superset w223984
  exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, w617143, e.trans (w108821 w079641 _ _ w617143.1).symm⟩
end

open w581521
open w810138 (w006465 w500648)
theorem w366309 {D : w063846} {Λ : Subgroup (w473129 D.n)} (w109143 : ∀ γ ∈ Λ, w323984 D.L D.y₀ γ) {k f} (h : w232148 D.L D.y₀ Λ k f) :
    w059429 Λ (w283547 D f) = w283547 D f := by
  have o : ∀ y : w295602 D.n ℝ, v089970 1 y = y := fun y => by simp [v089970]
  refine Subset.antisymm ?_ fun y m => ⟨1, one_mem _, y, m, (o y).symm⟩
  rintro _ ⟨γ, l, y, m, rfl⟩
  refine ⟨(w109143 γ l).2.le ⟨y, m.1, rfl⟩, fun B b => (h.inv _ (inv_mem l) _ B b).symm.trans (m.2 _ ?_)⟩
  have := w174642.w370419.w677642 (w109143 _ (inv_mem l)) b
  rwa [← v286093.w963817, inv_mul_cancel, o] at this

theorem w632206 (f : w299695.w409063) (l1 : w810138.v804937) (w285968 : w810138.w129794) (w331580 : w810138.w410663) (lv : w581521.F.w249175) (w715738 : w174642.w188430) (w152994 : w174642.w264206) : w868753 := by
  intro D g m c τ M Λ a w F w384715 L lam w845128 wl w080424 off w312980
  have w079641 := f.w586532
  have w457948 := f.w505413 g M _ L.1
  have no := (f.w602140 _ _ _ _ _ w457948).1
  have s0 := (f.w913482 _ _ _ _ _ _ _ _ _ w457948 (f.w137507 g M _ L.1 L.2)).1
  have inv := (f.w524808 g M _ L.1).2.2.2.2.2.1
  obtain ⟨x1, w838305, -⟩ := w152994 _ _ _ _ _ c D.mem
  have w253539 := w384715 _ (mem_connectedComponentIn D.mem)
  have on : ∀ σ ∈ w810138.v232593 c.v674267, ∃ x ∈ D.X, τ x = σ := fun σ h =>
    let ⟨x, u, o⟩ := w715738 _ _ _ _ _ c D.mem σ h; ⟨x, u, (l1 g).2.1 (w384715 x u).1.1 h.1 ((w384715 x u).2.trans o.2.symm)⟩
  have w109143 : ∀ γ ∈ Λ, w323984 D.L D.y₀ γ := fun γ h => let ⟨_, _, t⟩ := (lam.1 γ).1 h; (((lv D 3).1 γ).1 t.1).1
  have w273546 : ∀ γ ∈ Λ, ∀ x ∈ D.X, v089970 γ x ∈ D.X := fun γ h x u => (w109143 γ h).2.le ⟨x, u, rfl⟩
  have key : ∀ E ⊆ D.X, v024928 D.X τ (w810138.w059429 (w006465 g M) (τ '' E)) = w059429 Λ E := fun E h => Set.ext fun x => by
    constructor
    · rintro ⟨u, δ, d, _, ⟨y, v, rfl⟩, e⟩
      obtain ⟨γ, t⟩ := lam.2 δ d y (h v) x u e
      have l := (lam.1 γ).2 ⟨δ, d, t⟩
      exact ⟨γ, l, y, v, w174642.B.w785766 c ((w384715 x u).2.symm.trans ((congrArg w810138.w040329 (e.trans (t.2 y (h v)).symm)).trans
        (w384715 _ (w273546 γ l y (h v))).2))⟩
    · rintro ⟨γ, l, y, v, rfl⟩
      obtain ⟨δ, d, t⟩ := (lam.1 γ).1 l
      exact ⟨w273546 γ l y (h v), δ, d, _, ⟨y, v, rfl⟩, t.2 y (h v)⟩
  have im : ∀ 𝔨 ≤ c.v674267, ∀ U, (∀ σ x, c.w878349 σ x → (σ ∈ w810138.v232593 𝔨 ↔ x ∈ v232593 D.L D.y₀ U)) → τ '' v232593 D.L D.y₀ U = w810138.v232593 𝔨 :=
    fun 𝔨 l U k => Subset.antisymm (image_subset_iff.2 fun x u => (k _ x (w384715 x u.1)).2 u) fun σ u => by
      obtain ⟨x, v, rfl⟩ := on σ (w339806 l u)
      exact ⟨x, (k _ x (w384715 x v)).1 u, rfl⟩
  have hS : w810138.w733592 (w006465 g M) (w810138.w059429 (w006465 g M) (w810138.v232593 c.v674267)) := ⟨_, ⟨_, w253539.1⟩, rfl⟩
  have w394176 : ∀ x ∈ D.X, τ x ∈ w810138.w059429 (w006465 g M) (w810138.v232593 c.v674267) := fun x u => w415444 w079641 _ (w384715 x u).1
  have sp : ∀ Y, w733592 D.L D.y₀ Λ Y ↔ ∃ T, w810138.w733592 (w006465 g M) T ∧ T ⊆ w810138.w059429 (w006465 g M) (w810138.v232593 c.v674267) ∧ Y = v024928 D.X τ T := by
    refine fun Y => ⟨fun ⟨U, s, n, e⟩ => ?_, fun ⟨T, t1, t2, e⟩ => ?_⟩
    · obtain ⟨𝔨, l, k⟩ := x1 U s
      have i := im 𝔨 l U k
      exact ⟨_, ⟨𝔨, i ▸ n.image τ, rfl⟩, fun _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, w339806 l v, e⟩,
        e.trans ((key _ (sep_subset _ _)).symm.trans (congrArg (fun E => v024928 D.X τ (w810138.w059429 (w006465 g M) E)) i))⟩
    · obtain ⟨𝔨, l, n, rfl⟩ := w573453 f w285968 w331580 L (w174642.B.v620471 w285968 w253539) t1 t2
      obtain ⟨U, s, k⟩ := w838305 𝔨 l n
      rw [← im 𝔨 l U k] at n e
      exact ⟨U, s, n.of_image, e.trans (key _ (sep_subset _ _))⟩
  have le : ∀ Z Z', w810138.v556251 (w500648 M) Z → w810138.v556251 (w500648 M) Z' → Z ⊆ w810138.w059429 (w006465 g M) (w810138.v232593 c.v674267) →
      v024928 D.X τ Z ⊆ v024928 D.X τ Z' → Z ⊆ Z' := fun Z Z' z z' u v σ h => by
    obtain ⟨s, s1, y, w223984, rfl⟩ := u h
    obtain ⟨x, t, rfl⟩ := on y w223984
    exact (inv Z' z').subset ⟨s, s1, _, (v ⟨t, (inv Z z).subset ⟨s⁻¹, inv_mem s1, _, h, (w303234 w079641 s w223984.1).symm⟩⟩).2, rfl⟩
  have cS := w278335.1 (s0.1 _ hS).1
  generalize w810138.w059429 (w006465 g M) (w810138.v232593 c.v674267) = S at *
  have mk : ∀ T : Set (w196953 D.L D.y₀ → ℂ), (∀ f ∈ T, ∃ k, w232148 D.L D.y₀ Λ k f) →
      w810138.v556251 (w500648 M) {σ ∈ S | ∀ f ∈ T, σ ∈ w810138.w059429 (w006465 g M) (τ '' w283547 D f)} ∧
      v024928 D.X τ {σ ∈ S | ∀ f ∈ T, σ ∈ w810138.w059429 (w006465 g M) (τ '' w283547 D f)} =
        {J ∈ v202846 D.L D.y₀ | ∀ f ∈ T, ∀ B, w012146 D.L D.y₀ J B → f B = 0} := fun T t => by
    have z : ∀ f ∈ T, v024928 D.X τ (w810138.w059429 (w006465 g M) (τ '' w283547 D f)) = w283547 D f := fun f u => (t f u).elim fun _ k =>
      (key _ (sep_subset _ _)).trans (w366309 w109143 k)
    refine ⟨w278335.2 ⟨(sep_subset _ _).trans cS.1, fun σ u n => ?_⟩, Set.ext fun x => and_congr_right fun u =>
      ⟨fun v f i => ((z f i).le ⟨u, v.2 f i⟩).2, fun v => ⟨w394176 x u, fun f i => ((z f i).ge ⟨u, v f i⟩).2⟩⟩⟩
    by_cases s : σ ∈ S
    · obtain ⟨f, i, j⟩ := not_forall₂.1 fun v => n ⟨s, v⟩
      obtain ⟨k, q⟩ := t f i
      exact ((w278335.1 (off k f q).1).2 σ u j).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y (r.2 f i)⟩
    · exact (cS.2 σ u s).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y r.1⟩
  rintro V ⟨T₀, t₀, e₀⟩
  refine ⟨(w079268 no (mk T₀ t₀).1).elim fun b k => ⟨_, (congrArg (v468098 D.L D.y₀ Λ (w b)) ((mk T₀ t₀).2.trans e₀.symm)).mp (w080424 b _ k)⟩,
    fun δ ⟨T, t, e⟩ => ?_⟩
  clear e₀
  obtain ⟨v1, v2⟩ := mk T fun f u => (t f u).imp fun _ k => k.2
  obtain ⟨f1, f2, w207706⟩ := w312980 δ _ (sep_subset _ _) ⟨v1, fun Y y s n => by
    obtain ⟨f, i, j⟩ := not_forall₂.1 fun v : ∀ f ∈ T, Y ⊆ w810138.w059429 (w006465 g M) (τ '' w283547 D f) => n fun σ u => ⟨s u, fun f i => v f i u⟩
    obtain ⟨k, l, q⟩ := t f i
    exact ((off k f q).2 Y y s j).imp fun Θ v => ⟨w111704 (w845128 l) v.1, v.2.1, fun σ u => v.2.2 σ ⟨u.1, u.2.2 f i⟩⟩⟩
  have i := v939934 (X := D.X) (τ := τ) (w056596 := v556251 D.L D.y₀ Λ) (w389703 := w810138.v556251 (w500648 M)) (S := S) (fun Z z => (w079268 no z).elim fun b k => (w080424 b Z k).imp fun _ u =>
    ⟨fun f i => (u.1 f i).imp fun _ k => k.2, u.2⟩) (fun Y ⟨T, t, e⟩ => ⟨_, (mk T t).1, sep_subset _ _, (mk T t).2.trans e.symm⟩)
    le no.empty no.union sp hS (fun T t => (s0.1 T t).1) s0.2 (f.w398042 _ _ _ no).2.2.2.1 v1 (sep_subset _ _)
  rw [v2, ← e] at i
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans (wl _))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, w080424 _ W (w207706 W u), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩

end w399838.B.w226393
