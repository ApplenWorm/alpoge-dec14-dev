module

public import P.M85788
public import P.M82739
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M94311
public import P.M07926

@[expose] public section

open Filter
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w347164

open w464698

theorem w266286 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} (h : w354531) {x y : W.M.F} {c : ℝ}
    (hn : w623087 x y c) : w623087 (h • x) (h • y) c :=
  (w088271 (W.w610832 h)).2 hn


theorem w090103 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : w354531} {g : w234091 p m} {i k c : ℕ} {w : w844553 p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : v481252 g (hyp 1 0) = hyp 1 0) (hgi : g.1 (v663444 k) i = 0)
    (w182117 : w205776 h (w357546 ι (v663444 k : w617383 p m)) = w357546 ι (g.1 (v663444 k))) :
    let a : w617383 p m := (p : ZMod (p ^ (m + 1))) ^ c • v663444 k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ w205776 h (w357546 ι a) = w357546 ι (g.1 a) := by
  intro a
  have w532320 : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm w532320), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact w072332 hH (off 0 (Ne.symm w532320))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, w357546, w080701.w246463]
    funext ω
    have e := congrFun w182117 ω
    simp only [w205776, Function.comp_apply, w357546] at e ⊢
    rw [e]

end w347164

open w347164 w464698 in
theorem w763819 : w347164 := by
  intro lim w395860 w535681 hz w727902 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs w802658 hw0 hwi hg0 hH
    w495259 w329077 hfix
  obtain ⟨u, hu, huw⟩ := w395860 p m w
  have w223371 : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      w205776 h (w357546 ι l.1) = w357546 ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact w090103 hw0 hwi hk hH (w495259 k hk).1 (w495259 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have w343311 : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (w223371 y hy).2.2.1
  have hc' : (w658767 u').v341837 (m + 1) (w988010 g w) :=
    w021584 (v660856 (w112142 g u)) (w571439 g huw)
  have step : ∀ E, h • w169362 hφ (X.a s • X.w857491 E (w270168 E u)) = w169362 hφ (X.a s • X.w857491 E (w270168 E u')) :=
    fun E => by
      have e := w535681 hz w727902 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E (w270168 E u) hs w802658
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact w223371 y hy) w329077 hfix
      rw [e]
      simp [u', w270168, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (w223371 l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (w988010 g w) w343311 hc'
  have t₁ : w775657 p (fun E => w169362 hφ (X.a s • X.w857491 E (w270168 E u'))) (h • w169362 hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact w266286 h ((w088271 hφ).2 (hE.smul _))⟩
  have t₂ : w775657 p (fun E => w169362 hφ (X.a s • X.w857491 E (w270168 E u')))
      (w169362 hφ (X.a s • O.pt (w988010 g w))) :=
    ⟨c₂, h₂.mono fun E hE => (w088271 hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end w920300.w296662.w565755.v084879
