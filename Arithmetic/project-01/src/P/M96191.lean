import P.M37638
import P.M20880

namespace v790910.w209888

open NumberField w217432
variable {K : w870640}

theorem w115726 (h : v937299) (X : w589644 K) {n : ℕ} (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := w207321 X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem w962414 {X : w589644 K} {s : Set (w207321 X)} (hs : s.Finite) :
    ∃ S : Finset w340002, ∀ g : v419327 K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : w207321 X => w253155 P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

variable [NumberField K]
end v790910.w209888
