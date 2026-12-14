module
public import P.M00354
public import P.M57505

@[expose] public section

universe u

namespace w439130.w611278.v100749

open MvPolynomial w768258

theorem w335197 (w657095 : w271629.{u})
    (w003287 : w176706.{u}) (w947021 : w490375.{u}) :
    w735171.{u} := by
  intro ι B _ _ _ _ C 𝔞 d₀ w895881 w102701 hex hloc
  obtain ⟨n₀, hn₀⟩ := w657095 ι B C d₀ hex
  exact ⟨n₀, fun d hd => w947021 ι B C d (fun n hn => hn₀ d hd n hn)
    (fun J w513829 => w003287 ι B C 𝔞 w895881 w102701 hloc J w513829 d)⟩

theorem w220098 {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B]
    (C : w768258 ι B) (q : ℕ) (m : ℤ) (hq : Fintype.card ι < q) :
    C.w063404 0 q m := by
  intro c e hc _ _ _
  have hc0 : c = 0 := by
    funext J
    by_contra w513829
    have := hc.card_eq J w513829
    have := J.card_le_univ
    omega
  refine ⟨0, 0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hc0, w103277, w617093]

theorem w601659 (huni : w437852.{0})
    (w564680 : w735171.{0}) (hpres : w885536.{0})
    (w886878 : w385382.{0}) (hbc : w895006.{0})
    (w307406 : w338050.{0}) (w559697 : w367856.{0})
    (hempty : w973361.{0}) : w943614 := by
  intro B ι _ _ _ _ 𝔞 hhom hloc
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, fun B' ν _ _ q m hm => hempty ι B B' ν 𝔞 q m hm⟩
  obtain ⟨C, hrank, w895881, w102701, hex⟩ := hpres ι B 𝔞 hhom
  obtain ⟨n₁, hn₁⟩ := w564680 ι B C 𝔞 0 w895881 w102701 (fun j _ => hex j 0) hloc
  obtain ⟨n₀, hn₀⟩ := huni ι B C
  refine ⟨n₀.toNat, fun B' ν _ _ q m hm => ?_⟩
  apply w559697 ι B B' ν 𝔞 q m
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι → (C.v288993 (algebraMap B B')).w219418 j n₁ :=
    fun j hj => w886878 ι B B' C n₁ (Fintype.card ι) (fun j' _ => hex j' n₁) hn₁ j (by omega)
  have w647838 : (C.v288993 (algebraMap B B')).w063404 0 q m := by
    rcases le_or_gt q (Fintype.card ι) with hq | hq
    · exact hn₀ B' (algebraMap B B') n₁ hex' m (by omega) q hq
    · exact w220098 _ q m hq
  exact w307406 ι B' (C.v288993 (algebraMap B B')) (𝔞.map (MvPolynomial.map (algebraMap B B')))
    hrank w895881 (hbc ι B B' (algebraMap B B') C 𝔞 w102701) q m w647838

end w439130.w611278.v100749
