import P.M10904
import P.M68630
import P.M04547
import P.M24404
import P.M85226

set_option autoImplicit false

noncomputable section
namespace w056784.G
open w810138 w810138.N w299695 w299695.G

theorem w149755 {g M b : ℕ} (h : v080436 2 g M) (w113447 : w299695.w767388 g M b) : w228282.w767388 g M (1 / v040221 g) (w102747 g M) := by
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have r1 := w517979 (v080436.w641148 g) hg
  have w247127 := (w387520 (D := v040221 g) ((v080436.w641148 g).E 1) (w718892 1 hg) (by omega)).1
  rw [w579519] at w247127
  exact ⟨w113447.w441847, ⟨one_div_pos.2 (Nat.cast_pos.2 (w546157 g)), fun τ hτ => (w113447.red.1 τ hτ).imp fun γ h => w113447.red.2.1 _ h⟩,
    w113447.base, ⟨_, Nat.cast_pos.2 (Nat.succ_pos _), w184017.w700193 (w546157 g) (w247127.trans h.le) le_rfl⟩, w113447.w670872⟩

theorem w467966 (h : w435721) {k : ℕ} (hk : 5 ≤ k) : w228282.w928204 k := fun g M l =>
  ⟨_, _, w149755 (l.mono (by omega) le_rfl) (h g M (l.mono hk le_rfl))⟩

theorem w765647 (h : w435721) (hq : ∀ g M, 0 < M → ∀ T, T ∈ w102747 g M ↔ w527224.w590911 T) {g M : ℕ} (l : v080436 6 g M)
    (lc : w228282.w642562.w603488 (g + g) M) : w228282.w642562.Lw g M := by
  have k : ∀ G, v080436 5 G M → ∃ c 𝒯, w228282.w767388 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ w527224.w590911 U := fun G l =>
    ⟨_, _, w149755 (l.mono (by norm_num) le_rfl) (h G M l), hq G M l.1⟩
  refine ⟨(h g M (l.mono (by norm_num) le_rfl)).dvd, ?_, lc⟩
  rintro G (rfl | rfl)
  exacts [k _ (l.mono (by norm_num) le_rfl), k _ l.v863677]

structure w872074 (k : ℕ) : Prop where
  good : w228282.w928204 k
  w248965 : w228282.w676879 k
  alg : w228282.w824166 k
  pair : w228282.w977105 k
  as : w228282.w039645 k
  w548667 : w228282.w646438 k
  w126701 : w228282.w714570 k
  w636601 : w228282.w018208 k
  w135957 : w228282.w302155 k
  w674115 : w228282.w642562.w283121 k

theorem v075138 (h : w435721) (c : w468798.Core) (m : w468798.v827334) (G : w228282.w486896) (l : w228282.w326116) (k : w228282.w582045) (b : w228282.w920562) {n : ℕ}
    (hn : 5 ≤ n) : w872074 (n + 1) :=
  have go := w467966 h (hn.trans n.le_succ)
  have al := w228282.C.w950401 G l b.hB1 go b.w860498 b.w878281 b.w094850 b.w673660 b.w686387 b.w946606
  have fa := w228282.w468798.w682557 w228282.w468798.w581994 (w228282.w468798.w423441 c m G l k b) go
  have ju := w228282.w145246 G l k b (w228282.w468798.v761038 c m G l k b).1 go al fa.1
  have w636601 := w228282.w104403 G l b go al
  ⟨go, w228282.C.w586761 G l b.hB1 go b.w860498 b.w686387, al, w228282.C.w329639 G l b.hB1 (w467966 h hn) b.w860498 b.w094850 b.w686387, fa.1, fa.2,
    ju, w636601, w228282.w537544 G l b go ju w636601, w228282.w642562.K.w933091 _⟩

end w056784.G
