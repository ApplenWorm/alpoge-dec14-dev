import Mathlib
import P.M92253

set_option autoImplicit false
noncomputable section
namespace w581521.w243304
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv w932892 v261831 w014786 w524132 w277309 v083616 v159054 v836415 w015331 w605271 w151962 w467740 w488775 w265173 w581013 w733139 w838313 v527894 v025341 w396890)

theorem w070473 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : w274932 P) (hQ : w274932 Q) :
    w274932 fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem w641289 {P Q : ∀ p, v921748 p → Prop} (hP : w119390 P) (h : ∀ p v, P p v → Q p v) : w119390 Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem w773395 {P Q : ∀ p, v921748 p → Prop} (hP : w119390 P) (hQ : w119390 Q) : w119390 fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := w070473 hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem w168618 {K K' : w559729} (hle : K ≤ K') {V : ValuationSubring ℂ} {p : ℕ} (h : w565168 K' V p) : w565168 K V p :=
  fun a ha => h a (hle ha)

theorem w128232 {P Q : ∀ p, v921748 p → Prop} (hP : v783488 P) (hQ : v783488 Q) : v783488 fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, w641289 (w773395 hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact w168618 le_sup_left hs
  · exact w168618 le_sup_right hs

theorem w386850 {P Q R : ∀ p, v921748 p → Prop} (hP : v783488 P) (hQ : w119390 Q) (h : ∀ p v, P p v → Q p v → R p v) : v783488 R := by
  obtain ⟨K, hK, hP⟩ := hP
  exact ⟨K, hK, w641289 (w773395 hP hQ) fun p v h' hs => h p v (h'.1 hs) h'.2⟩

theorem w044700 : w181931 := by
  intro w467892 w525067 hRA w775401 w892917 w019052 w448662 w333706 w181178 w857084 w077450 w646464
  intro S hS D c 𝔱 M T o m w886819 hM h3 hIs
  have w561748 : w470272 (S.C D) c 𝔱 := w077450 D (S.C D) c 𝔱 ⟨S⟩ w886819
  obtain ⟨r, -, hr, hrM, w115381⟩ := w448662.2 _ (w646464 S hS D c 𝔱 M T o m w886819 hM h3 hIs) M hM
  have w562043 := w892917 D (S.C D) M T o m hM h3 hIs c 𝔱 r w886819 w561748 hr hrM w115381
  have w624850 := (w333706 D c 𝔱 w886819).1
  obtain ⟨x, hxc, hxQ⟩ := (w019052 D (S.C D) M T o m hM h3 hIs).1 c w624850
  have w462405 : w119390 fun p v => m.w300491 v.V x := by
    obtain ⟨N, hN, h⟩ := (w467892 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have w961347 := w775401 D c 𝔱 3 w886819 (by norm_num)
  have w190810 := (w181178 D c 𝔱 w886819).1
  have hG := (w019052 D (S.C D) M T o m hM h3 hIs).2
  have hL := w857084 D (S.C D) M T o m hM h3 hIs
  have w643367 := hL.2.2 c 𝔱 w886819
  refine w386850 (w128232 w562043 w961347)
    (w773395 hG (w773395 hL.2.1 (w773395 w643367 w462405))) ?_
  rintro p v ⟨hb, ht⟩ ⟨hgd, w667311, w491648, w167635⟩ N j A hN hA
  obtain ⟨δ', w472162⟩ := ht _ w190810
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := w472162.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (w525067 T m v.V p hgd.1 x).1 w167635
  obtain ⟨s, Φ, w816854, -⟩ := hb δ x I τ w472162 hxc hxQ hτ
  obtain ⟨A', hA', w980278, -⟩ := w667311 N j hN
  have w732227 : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst w732227
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A w816854 w980278 (w491648 N j A δ hN hA w472162)

end w581521.w243304
