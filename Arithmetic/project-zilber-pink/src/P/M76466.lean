import P.M73758
import P.M20384

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754 w581521.w234091 w581521.w234091.w544874
open v805736.w446365 (w253824)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} (v : w579524) (ar : v724242 D.L D.y₀ Γ)
include v ar

theorem w154299 (w962180 : w876214) (w685942 : w262357) (ms : w167898) {S : w911996} (w040329 : w650551 S) : w410865 D.L D.y₀ Γ := fun c s d x i => by
  classical
  have a := w441847 v ar
  obtain ⟨u, p, q⟩ := w622782 v w685942 a.g1 c
  obtain ⟨t, r⟩ := w163929 v w685942 a.g1 c i
  obtain ⟨E, e, h⟩ := v592540 D D
  obtain ⟨Δ, g, b⟩ := w255969 h v ar ar
  obtain ⟨m, ga⟩ := w670872 v w962180 b (w803672 v h g p) ms w040329 (s ∪ t)
  replace b := w441847 v b
  have up : ∀ {s' : Finset ℂ} {d' y}, c.w943908 s' d' y → s' ⊆ s ∪ t → d' ≤ d + 1 → w773707 (s ∪ t : Finset ℂ) (d + 1) (u y) := fun w l l' =>
    (w237743 (p.ne _ w.1) ((q _ _ _).1 w).2).imp fun _ o => ⟨o.1.trans l', fun σ f => o.2 σ fun z k => f z (l k)⟩
  have cp := fun T (k : w733592 E.L E.y₀ Δ T) => (v.n1 _ _ _ a.n).2.1 _ (w741610 h v g a b ((b.snd v).1 T k).1 i)
  refine ⟨_, ((((w452492 E.n (((d + 1) * (d + 1) + 2) ^ m)).image fun U => w059429 Δ (v232593 E.L E.y₀ U)).inter_of_left
    {T | w733592 E.L E.y₀ Δ T}).biUnion fun T k => (cp T k.2).1).image fun Y => Classical.epsilon (· ∈ Y), fun y j w => ?_⟩
  have z := (w719340 h x y).2 ⟨i, w.1⟩
  obtain ⟨γ, o, k⟩ := ga _ _ z ((funext (w771944 u u)).symm ▸ w283938 (up r Finset.subset_union_right le_add_self)
    (up w Finset.subset_union_left le_self_add))
  have z' := L.w958473 (w893910 v.lv (b.g1 o) z)
  have l := b.v540313 v z
  have l' := b.v540313 v z'.1
  have f := (l'.2 ⟨l.1.1, b.v308409 ((b.snd v).1 _ l.1.1).1 o l.1.2⟩).antisymm (l.2 ⟨l'.1.1,
    (congrArg (· ∈ _) (w303234 γ _)).mp (b.v308409 ((b.snd v).1 _ l'.1.1).1 (inv_mem o) l'.1.2)⟩)
  obtain ⟨Y, w223984, y2⟩ := (cp _ l.1.1).2.le l.1.2
  obtain ⟨G, g1, g2, w731638⟩ := v233583 h v g a b l.1.1 w223984.1.1 w223984.1.2 y2
  have w456038 : E.sd (w426023 e x y) = _ := (b.w384715 _ _ (L.w115923 (L.w958473 z))).2.symm.trans
    ((congrArg _ g2).trans ((b.w384715 _ _ (L.w115923 g1)).2.trans (w900787 h g1)))
  have w475049 := w140303 h i w.1 j
  have w303567 : D.sd x ≤ _ := w914503 (w731507 (w546915 h g1))
  have w824431 := (w986837 v.n1 a.n w731638).trans (a.w384715 _ _ (w697107 h g1).1).2.le
  obtain ⟨β, w747348, _, rfl, w583709⟩ := (w265577 v.n1 a.n (a.v749107 w.1).1 w223984.1.1 (a.w604837 w223984.1.1.1 (singleton_subset_iff.2 y2))
    (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) w223984.1.1.2.1)
  exact ⟨β, w747348, Y, mem_biUnion ⟨⟨_, k, (congrArg (w059429 Δ) (w405687 z').2).trans f⟩, l.1.1⟩ w223984, w583709⟩
theorem w852761 (h : v419420 D.L D.y₀ Γ) : w241929 D.L D.y₀ Γ := fun δ => (h.2 δ).imp fun C c V u => by
  have a := w441847 v ar
  replace c := (c V u).1
  unfold w061664 w316019 at c
  unfold dim v043199 w989219 at c ⊢
  rw [a.e] at c ⊢
  change {W | w810138.F.w061664 D.X (w296653 D Γ) (w733592 D.L D.y₀ Γ) V W}.encard ≤ C at c
  refine ⟨c.trans' (encard_le_encard fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩), fun S w
    (d : w810138.F.dim D.X (w296653 D Γ) V = 1) s => ⟨_, (encard_image_le (fun Y => Classical.epsilon (· ∈ Y)) _).trans c,
      fun T t (l : w810138.F.dim D.X (w296653 D Γ) T + 2 ≤ w810138.F.dim D.X (w296653 D Γ) S) J j => ?_⟩⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := w199134 (X := D.X) (𝓕 := w296653 D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨w265577 v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [w873941 v.n1 a.n t]
    omega
  · obtain ⟨p1, p2⟩ := a.v749107 (w253824 w.1 j.1)
    obtain ⟨γ, g, _, rfl, z⟩ := Classical.epsilon_spec (p := (· ∈ w059429 Γ {J})) p1.2.1
    refine ⟨γ, g, _, ⟨p1, a.w604837 w.1 (singleton_subset_iff.2 j.1), fun W i k k' => ?_⟩, z⟩
    have := ((v.n1 _ _ _ a.n).2.2.2.2 _ p1).2 W i k
    have := w199134 (X := D.X) (𝓕 := w296653 D Γ) t (a.w604837 ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [w265577 v.n1 a.n i w k' (by omega), w873941 v.n1 a.n s]
    omega

end w581521.v405338
