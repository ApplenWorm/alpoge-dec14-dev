import P.M62222
import P.M25717
import P.M68931
import P.M28108
import P.M62102
import P.M08370
import P.M73280

set_option autoImplicit false
noncomputable section
namespace w399838.H.G
open w581521 w581521.H w581521.w399875 w399838.K w497977 Ab
theorem v321794 : w320188 := fun ch w109143 lv w924829 w497427 w485162 w525304 w779923 D R c₀ h l => by
  have z := w476996 h
  have b := w693945.w641148 h.w641148 (j := 6)
  have le : ∀ {P : ℕ → Prop} {c}, P c → c ≤ (w975141 b).v836415 99 → Le R 120 P := fun p q => ⟨_, q.trans (w693945.w400815.le.trans (w693945.w743159 (by decide))), p⟩
  have := z.o153732
  have := z.dt
  have : w219439 (w975141 b) c₀ 0 := ⟨w693945.v381367 (j := 6) l⟩
  obtain ⟨g, g1, g2⟩ := w220504 (w779923 (Fin D.n × Fin D.n) _ (w693945.w641148 b (j := 1)) (o097893 (w975141 b) _ 1))
  have : w219439 (w975141 b) g 9 := ⟨g1.trans (w693945.w400815.le.trans (w693945.w743159 (by decide)))⟩
  have : w219439 (w975141 b) (Module.finrank ℝ (w427199 D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) 9 := ⟨by
    rw [Module.finrank_matrix, Module.finrank_self]; exact o097893 _ _ _⟩
  obtain ⟨u, u1, w780697⟩ := z.us
  have : w219439 (w975141 b) u 0 := ⟨u1⟩
  obtain ⟨e, _, e2⟩ := w870356 z
  obtain ⟨p, _, p2⟩ := w714008 lv z
  obtain ⟨t, _, t2⟩ := w508550 z
  obtain ⟨n, _, w570428⟩ := w354997 (s := w975141 b) lv (w254881 D) g2
  obtain ⟨k, _, w475049⟩ := w500762 (s := w975141 b) (c₀ := c₀) w924829 w525304 e2 (w501336 w780697) p2 (w279835 ch w109143 z) w570428
  exact ⟨le e2 (o097893 _ _ _), le (w254881 D) (o097893 _ _ _), le (w900886 g2) (o097893 _ _ _), le (w704121 lv w180622 w474483 (w254881 D) t2) (o097893 _ _ _),
    le (w088327 lv w497427 w485162 (w243065.w796275 D)) (o097893 _ _ _), le (w501336 w780697) (o097893 _ _ _), le w475049 (o097893 _ _ _)⟩
end w399838.H.G
