import P.M97865
import P.M61824
import P.M50402
import P.M98300

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w336758
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem w518605 (ok : v364617 p (w868153 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : w080701.w328301) {a : w617383 p m}
    (ha : w820074 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.w966821 (w868153 U) lam ι (v642264 a i) = S.G (w868153 U) (m + 1) i (w080701.w205776 g (w357546 ι a)) := by
  rw [S.w530185 (w616680 a i), S.w930692 ok.pf ha hi, (S.w907751 ok.pf hi).eqv g _ (w308142 ha)]

theorem w991830 (hU : IsOpen U) (hI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) {o : ℕ} (ι : ℕ ↪ ℕ) {a : w617383 p o}
    (ha : a 0 = 1) (N' : w816164 W.M) (hu : N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)))
    (hd : N'.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.v286093 p D c (S.w966821 (w868153 U) lam ι (v657442 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.w308583 hU hI ok o ι
  have hN : N' = (X.w110838 0).map hφ := w816164.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.w778701]; rfl)
    (by rw [hd, ← e _ (.inr (w995239 _ _)), ← X.w198644]; rfl)
  obtain ⟨c, hc⟩ := X.w717780 ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (w816164.v286093.v274980 hφ).2 (hD ())

end w336758

open w336758 in
theorem w494711 : w336758 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c w920358 N' _ w418967 _ w435227 w516984
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({w573943 p o ι 1, w573943 p m ι 1} : Finset _)
  have w760408 : w080701.w369767 fun ω => w080701.v040221 p (o + 1) (w357546 ι (v663444 1 : w617383 p m) ω) := by
    have := (w575947 (ι := ι) (l := 1) (m := m)).comp
      (w080701.w904530 (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [w080701.w659106 hle]
    exact this
  obtain ⟨g, hg, w247319⟩ := w080701.conj (Z := w357546 ι (v663444 1 : w617383 p o))
    (Z' := fun ω => w080701.v040221 p (o + 1) (w357546 ι (v663444 1 : w617383 p m) ω)) (I := I)
    (w108994 (by simp [I]))
    (fun _ _ h => congrArg (w080701.v040221 p (o + 1)) (w108994 (by simp [I]) h))
    (w080701.w063112.w664926 w575947 w760408)
  have hd : Disjoint {w573943 p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have w955478 : w080701.w205776 g (w357546 ι (v663444 0 : w617383 p o)) = w357546 ι (v663444 0) :=
    v084879.w560690.w525708 hg hd (w108994 (Finset.mem_singleton_self _))
  set a : w617383 p o := v663444 0 + (p : ZMod (p ^ (o + 1))) ^ c • v663444 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (w868153 U) (o + 1) (o + 1) (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c *
      w357546 ι (v663444 1 : w617383 p m) ω)) = g • S.w966821 (w868153 U) lam ι (v657442 a) := by
    rw [show v657442 a = v642264 a (o + 1) from (w103036 a).symm, w518605 S ok ι g (w616397 ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun w955478 ω
    have e1 := congrFun w247319 ω
    have w337609 := congrFun w418967 ω
    simp only [w080701.w205776, Function.comp_apply] at e0 e1 w337609 ⊢
    simp only [a, w357546, w080701.w964112, w080701.w246463] at e0 e1 ⊢
    have hp : w080701.v040221 p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) = (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [w080701.w659106 hle, map_pow, map_natCast]
    rw [w080701.w315292 hle, w080701.w574632 hle, w337609, e0, e1, hp]
  have up := (v084879.w926814 p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have w807418 := (w051482 p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.w610832 g) = N' := w816164.ext (by show g • N'.up = N'.up; rw [w435227]; exact up)
    (by show g • N'.w807418 = N'.w807418; rw [w516984]; exact w807418)
  obtain ⟨c', hc'⟩ := w991830 S hU hI ok ι ha N' w435227 w516984
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (w816164.v286093.v274980 (W.w610832 g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end w439130.w906888.w565755
