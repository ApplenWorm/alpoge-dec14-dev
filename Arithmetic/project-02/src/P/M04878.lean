module
public import P.M45519
public import P.M57073
import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w146430
open MvPolynomial w439130.V.w618655

variable (S : w192698)

private theorem w543022 (c : S.G.v294081 S.E) : S.const S.E c = c :=
  (S.G.w508735 S.homogeneous _ (w473788.v294081.w627354 c)).ext
    (by simpa using w473788.v294081.w627354 c)

private def w886253 (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (Sum.elim X fun i => C (c i)) (S.G.law j l)

private theorem w630684 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) (v : Fin (S.r + 1) → L) :
    aeval v (w886253 S j c l) = aeval (Sum.elim v fun i => algebraMap S.E L (c i)) (S.G.law j l) := by
  change ((aeval v).restrictScalars S.k) (w886253 S j c l) = _
  rw [w886253, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext s
  cases s <;> simp

theorem w228212 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (w420806 : w660701 G)
    {g m : ℕ} {θ : S.k} (hS : S.w534570 g θ) (hgm : g ≤ m) {Ω : Type} [Field Ω] [CharZero Ω]
        [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin
        (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.w470033 g P o ξ T) {x : S.G.v294081 S.E} {w : Fin
        (S.r + 1) → S.E}
    (hx : x.v753664 w) (hgen : w206673 (G^[6] m) ξ T w) {u : S.G.v294081 S.E} {c : Fin (S.r + 1) → S.E}
        (hu : u.v753664 c)
    (hc : ∀ l, w536890 m fun _ : Unit => c l)
        (hxu : x + u ∈ S.w213036 P) : u ∈ S.w885065 P := by
  classical
  have hR : v074912.v801307 G := hT.1.2.1
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t :=
    (S.w588566 _).1 hP.2.2.1
  set c' := (-u).1.rep
  have w636685 : (-u).v753664 c' := w473788.v294081.w627354 _
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E x (-u) w c' hx w636685
  have hj' : aeval w (w886253 S j c' l₀) ≠ 0 := by
    rw [w630684]
    simpa using hj
  have w362108 : (x + u).v753664 fun l => aeval w (w886253 S j c' l) := by
    have h : (x - -u).v753664 fun l => aeval (Sum.elim w c') (S.G.law j l) :=
      S.G.sound S.E x (-u) w c' hx w636685 j l₀ hj
    rw [sub_neg_eq_add] at h
    convert h using 2 with l
    rw [w630684]
    simp
  have w037857 : aeval ξ (w886253 S j c' l₀) ≠ 0 := fun h0 => hj' (hgen.1 _ h0)
  have w911629 : (S.const Ω (-u)).v753664 fun l => algebraMap S.E Ω (c' l) :=
    S.G.w508735 S.homogeneous _ w636685
  have hη : (P + S.const Ω u).v753664 fun l => aeval ξ (w886253 S j c' l) := by
    have w713276 : aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l₀) ≠ 0 := by
      rwa [← w630684]
    have h : (P - S.const Ω (-u)).v753664 fun l =>
        aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l) :=
      S.G.sound Ω P _ ξ _ hP.2.1 w911629 j l₀ w713276
    rw [map_neg, sub_neg_eq_add] at h
    convert h using 2 with l
    exact w630684 S j c' l ξ
  have hcs : ∀ l, w854558 m (fun t : T => ξ t) (algebraMap S.E Ω (c l)) := by
    intro l
    obtain ⟨H, hH, hb, hz⟩ := hc l
    refine ⟨rename (fun _ : Unit => (none : Option T)) H, fun h => hH ?_, hb.rename _, ?_⟩
    · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
    · rw [aeval_rename]
      have : ((fun o : Option T => o.elim (algebraMap S.E Ω (c l)) fun t : T => ξ t) ∘
          fun _ : Unit => (none : Option T)) = algebraMap S.E Ω ∘ fun _ => c l := rfl
      rw [this, aeval_algebraMap_apply, hz, map_zero]
  have w281119 : (S.const Ω u).v753664 fun l => algebraMap S.E Ω (c l) := S.G.w508735 S.homogeneous _ hu
  obtain ⟨-, b, -, hb, hbs⟩ := w192698.w630790 S hR hG (hS.mono hgm) hyT hP.2.1 w281119
    (fun l => (hP.2.2.2 l).mono hgm) hcs
  have hr' : S.r + 1 ≤ G^[3] m := hr.trans (hgm.trans (hG.w016201 3 m))
  have hle : G (G^[3] m) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hG.w324033 (by norm_num) le_rfl
  have w546710 : P.w440010 S.E (P + S.const Ω u) :=
    w420806 S (G^[3] m) Ω Ω P o ξ T hr' (hP.mono (hgm.trans (hG.w016201 3 m))) (Fin (S.r + 1)) ξ T w
      (by simpa using hr') hP.2.2.1 (hgen.mono hle) (P + S.const Ω u) (x + u)
      (fun l => w886253 S j c' l) b hη w362108 hb hbs hxu
  rw [S.w594019]
  intro p hp
  have h := w192698.w382609.w130611 S hp u
  rw [w543022] at h
  exact w473788.v294081.w440010.trans w546710 h

end w387988.w430892.w146430
