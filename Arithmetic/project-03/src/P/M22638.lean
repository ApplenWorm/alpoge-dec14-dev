module
public import P.M57647
public import P.M80595
public import P.M54223
public import P.M24525
public import P.M02281

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {G : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ} {Ω : Type}

section Degrees

variable {R : Type} [CommRing R] (hG : w767388 G) (hb : s.w841495 (G^[0] b)) (t : w201712 s R)
include hG hb

private theorem w779687 (c : s.σ.Γ) : (w900740 R).w284285.size (t.w399135 c) ≤ G^[8] b :=
  (w900740 R).w126988 hG (hb.model.w292778 hG) fun _ => w947602 _

private theorem w709722 (η : s.w114624) : (w900740 R).v185148.size (t.w418377 η) ≤ G^[1] b :=
  (w153303 _).trans_le ((t.w593839 η).2.trans (hb.w365779 hG η))

private theorem w345164 (c : s.σ.Γ) :
    (w900740 R).w284285.size (derivative (t.w399135 c) ^ s.σ.w095456) ≤ G^[13] b :=
  (w900740 R).w284285.v049081 hG ((w900740 R).v185148.w264976 hG (w779687 hG hb t c))
    (hG.up (hb.model.w292778 hG) (by norm_num))

private theorem w911549 (η : s.w114624) : (w900740 R).w284285.size (t.w611455 η) ≤ G^[13] b := by
  rcases η with c | v
  · exact w345164 hG hb t c
  · have hc : (w900740 R).v185148.size (t.w393044 (.inr v)) ≤ G^[3] b :=
      (w900740 R).v185148.v904578 hG ((w900740 R).w655083 hG (w947602 _))
        ((w900740 R).v185148.v796781 hG (w709722 hG hb t _) ((w900740 R).w655083 hG (w947602 _)))
    have w573381 : (w900740 R).v185148.size (w473284 t.v455516 v) ≤ G^[5] b :=
      (w900740 R).w382097 hG (hG.w623132 hb.branch.values) (fun _ => w947602 _) v
    exact hG.up ((w900740 R).v185148.w655083 hG ((w900740 R).w702655 hG w573381 (hG.up hc (by norm_num))))
      (by norm_num)

end Degrees

namespace w936449

private theorem w400587 (hG : w767388 G) (hb : s.w841495 b) (V : w936449 s d Ω)
    (t : w201712 s V.v276569) (w568790 : ∀ c o, (t.w399135 c).map (mapRingHom (V.v080867 o)) = (V.C o).G c)
    (hπ : ∀ o, (w609803.w270279 t.branch).map (V.v080867 o) = (V.C o).π)
    (w751357 : w609803.v782116 t.branch t.core) (η : s.w114624) :
    ∃ (U : V.v276569[X][Y]) (D : V.v276569[X]), (∀ o, D.map (V.v080867 o) ≠ 0) ∧ t.w399135 (s.w702092 η) ∣
      U * (derivative (t.w399135 (s.w702092 η)) ^ s.σ.w095456 * Polynomial.C (derivative (t.w418377 η))) -
        Polynomial.C (D.comp (t.w393044 η)) ∧
      (w900740 _).w284285.size U ≤ (w126701 G)^[64] b ∧ D.natDegree ≤ (w126701 G)^[64] b := by
  have hH : w767388 (w126701 G) := hG.w812168 1
  have w055743 : s.w841495 ((w126701 G)^[0] b) := hb
  have hρ : t.v200100 η * t.w774887 η = 1 := by
    rcases η with c | v
    · simp [w201712.v200100, w201712.w774887]
    · exact w751357.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.w095456 := lt_of_lt_of_le (by norm_num) s.σ.w234588
  have w713276 : ∀ o, aevalAeval ((V.C o).w940468 (s.w702092 η)) ((V.C o).w225255 (s.w702092 η))
      ((derivative (t.w399135 (s.w702092 η)) ^ s.σ.w095456 * Polynomial.C (derivative (t.w418377 η))).map
        (mapRingHom (V.v080867 o))) ≠ 0 := fun o => by
    have hP := ((V.C o).w400542 (s.w702092 η)).v915263.2.1
    rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, w568790, map_mul, map_pow, Polynomial.map_C,
      aevalAeval_C]
    refine mul_ne_zero (pow_ne_zero _ hP) ?_
    rcases η with c | v
    · simp [w201712.w418377]
    · have w162620 : (t.w418377 (.inr v)).map (V.v080867 o) = (V.C o).π := hπ o
      rw [coe_mapRingHom, ← derivative_map, w162620]
      intro h0
      have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
        (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
      have hD : derivative (V.C o).π = 0 :=
        transcendental_iff.1 ((V.C o).w548443 s.σ.w827718) _ h0
      have := derivative_eq_zero.1 hD
      have := s.β.d_pos
      omega
  have hE : (w900740 _).w284285.size
      (derivative (t.w399135 (s.w702092 η)) ^ s.σ.w095456 * Polynomial.C (derivative (t.w418377 η))) ≤ (w126701 G)^[14] b :=
    (w900740 _).w284285.v904578 hH (w345164 hH w055743 t _)
      (hH.up ((w900740 _).v185148.w655083 hH ((w900740 _).w264976 hH (w709722 hH w055743 t η)))
        (by norm_num))
  obtain ⟨U, D, hU, w547519, hdvd, hD⟩ := (w900740 _).w508572 hH (c := t.v903378 η) hn (s.w640541 η)
    (t.w941847 _) (t.w593839 η) hρ (hH.up (w055743.model.w292778 hH) (by norm_num))
    (hH.up (w055743.w365779 hH η) (by norm_num)) (hH.up (w779687 hH w055743 t _) (by norm_num)) hE
    (hH.up (w709722 hH w055743 t η) (by norm_num)) (w947602 _) (w947602 _) (w947602 _)
  exact ⟨U, D, fun o => hD _ _ (V.v080867 o) _ _ (by rw [w568790]; exact ((V.C o).w400542 _).w342427) (w713276 o), hdvd,
    hU, (w153303 D).symm.trans_le w547519⟩

end w936449

theorem w084521.w877188 (hG : w767388 G) (hs : s.w026923) (hb : s.w841495 b)
    (V : w084521 hT s d Ω) {U w622650 q w389306 : V.v276569} (hU : U * w622650 = 1) (hq : q * w389306 = 1) :
    ∃ t : w201712 s V.v276569, t.U = U ∧ t.w622650 = w622650 ∧ t.q = q ∧ t.w389306 = w389306 ∧
      (∀ o, (V.C o).w200862 (V.f o) (t.w560990 (V.v080867 o))) ∧
      ∀ o, (t.w560990 (V.v080867 o)).w841495 (w900740 _) (w126701^[2] G b) := by
  classical
  have hH : w767388 (w126701 G) := hG.w812168 1
  have w055743 : s.w841495 ((w126701 G)^[0] b) := hb
  obtain ⟨x, y, w925012, w, W, w359813, w061005, w620509, w568790, hπ, w107972, hw0, w703229, w292249, w900683⟩ := V.w066877 hs
  let t₀ : w201712 s V.v276569 := ⟨x, y, w925012, U, w622650, q, w389306, 0, 0, 0, 0⟩
  choose Uc D hD hUc w884762 hDs using w936449.w400587 hG hb V.tow936449 t₀ w568790 hπ w061005
  choose l hl hln using fun η => w314732.w125758 (D η) (hD η)
  have key : ∀ η, t₀.w399135 (s.w702092 η) ∣
      (Polynomial.C (Polynomial.C (t₀.v200100 η)) * t₀.w611455 η * Uc η) *
        (derivative (t₀.w399135 (s.w702092 η)) ^ s.σ.w095456 * Polynomial.C (derivative (t₀.w418377 η))) -
      Polynomial.C (Polynomial.C (t₀.v200100 η)) * t₀.w611455 η * Polynomial.C ((D η).comp (t₀.w393044 η)) := fun η => by
    have := (hUc η).mul_left (Polynomial.C (Polynomial.C (t₀.v200100 η)) * t₀.w611455 η)
    convert this using 1
    ring
  let t : w201712 s V.v276569 := ⟨x, y, w925012, U, w622650, q, w389306,
    fun η => Polynomial.C (Polynomial.C (t₀.v200100 η)) * t₀.w611455 η * Uc η, D, l, fun η => (D η).natDegree⟩
  have w632393 : t.w776169 := ⟨w359813, w061005, w620509, hU, hq, hl, key⟩
  have w473490 : ∀ η, (w900740 V.v276569).w284285.size (t.w810337 η) ≤ (w126701 G)^[66] b := fun η =>
    (w900740 _).w284285.v904578 hH
      ((w900740 _).w284285.v904578 hH ((w900740 _).v185148.w655083 hH ((w900740 _).w655083 hH (w947602 _)))
        (hH.up (w911549 hH w055743 t₀ η) (by norm_num)))
      (hH.up (w884762 η) (by norm_num))
  have hj : ∀ {n : ℕ}, n ≤ (w126701 G)^[66] b → n ≤ w126701^[2] G b := fun h => hG.w219179 (k := 1) (by norm_num) h
  have w319989 : ∀ η, (D η).natDegree ≤ (w126701 G)^[66] b := fun η => hH.up (hDs η) (by norm_num)
  refine ⟨t, rfl, rfl, rfl, rfl, fun o => ⟨w632393.map (V.v080867 o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨w o, hw0 o, fun c c' j => ?_⟩⟩, fun o => ⟨fun _ => w947602 _, fun _ => w947602 _,
      fun _ _ _ => w947602 _, w947602 _, w947602 _, w947602 _, w947602 _,
      fun η => hj ((w908422 (w900740 V.v276569) _ _).trans (w473490 η)),
      fun η => hj ((w652434 (w900740 V.v276569) _ _).trans ((w153303 _).trans_le (w319989 η))),
      fun η => hj ((w652434 (w900740 V.v276569) _ _).trans
        ((w153303 _).trans_le ((hln η).trans (w319989 η)))),
      fun η => hj (w319989 η)⟩⟩
  · exact (w201712.w034425 _ _ c).trans (w568790 c o)
  · exact (w609803.w926879 _ _).trans (hπ o)
  · exact funext fun i => w107972 o i
  · have h := w900683 o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.w028586, w703229] at h
    rw [w201712.w376797]
    exact h
  · have h := w900683 o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.w215328.ne c' j l hl
    rw [s.σ.w778034, w292249] at h
    rw [w201712.w376797]
    exact h

end w439130.w250134
