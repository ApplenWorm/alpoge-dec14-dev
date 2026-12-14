import P.M64945
import P.M35644
import P.M69452
import P.M01681
import P.M88122
import P.M12953

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v234420.w727035.w518530
open w357961 w357961.w075803 w903466 v767560 w439130.E.v208099 w439130.E.v234420

section Copy
variable {K : Type} [Field K]

def w215091 (A : w058570 K) (I : Finset v642603) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  v747052.v968609 (w127576 w142571.v818032 A.F I) ι S

theorem w215091.mono {A : w058570 K} {I J : Finset v642603} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : w215091 A I S) (le : I ⊆ J) : w215091 A J S :=
  v747052.v968609.mono (𝒰 := w127576 w142571.v818032 A.F I) (𝒱 := w127576 w142571.v818032 A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.v426630 le, e⟩) h

theorem w118358 {A : w058570 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.v968609 S) :
    ∃ I, w215091 A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, w215091 A I S) →
      (∃ I, w215091 A I T) →
      ∃ I, w215091 A I S ∧ w215091 A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a

theorem w460015 (A : w058570 K) (prod : w313321 w142571.v818032 A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (w395860 : ∀ a, A.v968609 (y.step a)) (mean : y.v463997 = 0)
    (N : Finset v642603) :
    ∃ (g : w357961.w354531 v642603) (I I' : Finset v642603), N ⊆ I ∧ Disjoint I I' ∧ (w253013 I).move g.1 = w253013 I' ∧
      dist y (A.v481252 g y) ^ 2 = 2 * w903466.w225675 y ^ 2 := by
  choose! J w513829 using fun (S : A.M.Sub Unit) (hS : A.v968609 S) => w118358 hS
  obtain ⟨I', g, hd, -, w746456, w566051⟩ := w946979.w596407 (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, w215091 A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (w513829 _ (w395860 a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have w937026 : ∀ a, w215091 A I' ((A.v481252 g y).step a) := fun a =>
    (A.act.hom g).v333374 (𝒰 := w127576 w142571.v818032 A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move w746456 w566051, e ▸ A.w844495 g x b hx⟩) (on a)
  have zero : ∀ I a, w215091 A I ((0 : A.M.F).step a) := fun I a => by
    rw [w560912.w767154]
    split_ifs
    exacts [v747052.v968609.top _, v747052.v968609.bot _]
  have w278090 := w322504.Indep.w274476 (prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _) A.mass on
      (zero _)
    (zero _) w937026 (mean.trans w560912.w745794.symm)
  rw [w360789, w305512, dist_comm 0, ← w903466.w225675, ← w903466.w225675, ← w206583 (A.v481252 g y), A.w808764,
      w206583] at w278090
  exact ⟨g, _, I', Finset.subset_union_right, hd, w746456, w278090.trans (two_mul _).symm⟩

end Copy

theorem w482408 {Γ : Type} {g : w354531} {I I' N : Finset v642603} (hN : N ⊆ I)
    (mv : (w253013 I).move g.1 = w253013 I') (E : w131897 → Γ) (hE : DependsOn E (N : Set v642603)) :
    DependsOn (w205776 g E) (I' : Set v642603) := by
  intro ω ω' e
  have h1 : (w253013 I') ω ω' := w359708.w947243.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := w359708.w947243.1 (w359708.w863001.1 h1)
  exact hE fun n hn => h2 n (hN hn)

theorem w927817 : w686943 := by
  intro A y hy N
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have w861866 : (Set.range y.w219048.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.v463997, rfl⟩)
  have words' : ∀ a, A.tow058570.v968609 (y.w219048.step a) := fun a => hy.2 (a - -y.v463997)
  obtain ⟨g, I, I', hN, hd, mv, w278090⟩ :=
    w460015 A.tow058570 A.prod w861866 words' (w560912.w432460 hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => w482408 hN mv E hE⟩
  have w506150 : (A.v481252 g y).w219048 = A.v481252 g y.w219048 := by
    show (A.v481252 g y).v933416 (-(A.v481252 g y).v463997) = A.v481252 g (y.v933416 (-y.v463997))
    rw [A.tow058570.w882102, A.tow058570.w136304]
  show dist y (A.v481252 g y) ^ 2 = 2 * w225675 y.w219048 ^ 2
  rw [w560912.w633724 hm, w506150, A.tow058570.w882102, sub_self, zero_pow two_ne_zero, add_zero]
  exact w278090

theorem w049079 : w180029 := fun _ _ => w927817

end w439130.E.v234420.w727035.w518530
