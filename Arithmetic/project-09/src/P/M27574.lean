import P.M87365

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 V.w618655 Computable

namespace w124432

abbrev w328335 : Type := ((ℕ × List v107705) × List ℕ × List v107705) × ℕ

abbrev w755983 : Type := List w838412 × List (List v107705) × v107705

def w305781 (N : ℕ) (T : List ℕ) (Q : List v107705) (cs : List w838412) (w032288 : List (List v107705)) (η : ℕ → ℂ) :
    Prop :=
  v352400 N T Q η ∧ (∀ L ∈ w032288, ∃ U ∈ L, ¬ ev N U η = 0) ∧ ∀ c ∈ cs, ¬ c.v225906 N T η

def w098644 (N : ℕ) (E : List v107705) (T : List ℕ) (Q : List v107705) (w032288 : List (List v107705)) (x : ℕ → ℂ) : Prop :=
  v922859 E x ∧ v352400 N T Q x ∧ ∃ L ∈ w032288, ∀ U ∈ L, ev N U x = 0

def w895908 (σ : List ℕ × w838412 → ℕ) (y : w328335 × w755983) : Prop :=
  (∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2) ∧ size y.2.2.2 ≤ y.1.2 ∧
  ¬ y.2.2.2.val (v918387 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 ∧
  (∀ η, w305781 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η → ¬ w597018 y.1.1.2.1 η) ∧
  ∀ x, ¬ (w098644 y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x ∧ ¬ y.2.2.2.val (v918387 y.1.1.2.1 x) = 0)


instance w814155 : Primcodable w838412 := inferInstance

instance w432683 : Primcodable w755983 := inferInstance

instance w238817 : Primcodable (w328335 × w755983) := inferInstance

variable {α : Type} [Primcodable α]

lemma w961933 (hT : w032250) {n : α → ℕ} {U : α → v107705} (hn : Computable n) (hU : Computable U) :
    v425721 fun a x => ev (n a) (U a) x :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => v918387 (List.range (n p.1)) (fun i => x i) p.2) hU
    (hT.pick (T := fun a => List.range (n a)) (ψ := fun (p : α × ℕ) x => x p.2)
      (Primrec.list_range.to_comp.comp hn) (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma w881087 (hT : w032250) {T : α → List ℕ} {U : α → v107705} (hT' : Computable T) (hU : Computable U) :
    v425721 fun a x => (U a).val (v918387 (T a) x) :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => v918387 (T p.1) (fun i => x i) p.2) hU
    (hT.pick (T := T) (ψ := fun (p : α × ℕ) x => x p.2) hT' (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma w628447 (hT : w032250) {φ : α → (ℕ → ℂ) → ℂ} (h : v425721 φ) :
    v310521 fun a x => φ a x = 0 := by
  simpa using hT.eq h (hT.int (f := fun _ : α => (0 : ℤ)) (const 0))

lemma w606972 (hD : w717639) (hV : w839236) :
    v750849 fun (y : w328335 × w755983) η => v352400 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 η :=
  hD.comp hV.2.1 (f := fun y : w328335 × w755983 => ((y.1.1.1.1, y.1.1.2.1), y.1.1.2.2))
    (v := fun p : (w328335 × w755983) × ℕ => p.2)
    (((fst.comp (fst.comp (fst.comp fst))).pair (fst.comp (snd.comp (fst.comp fst)))).pair
      (snd.comp (snd.comp (fst.comp fst)))) snd

lemma w825399 (hD : w717639) (hT : w032250) (hV : w839236) :
    v750849 fun (y : w328335 × w755983) η => w305781 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η := by
  have hN : Computable fun y : w328335 × w755983 => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have w414016 : Computable fun y : w328335 × w755983 => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hU : v750849 fun (y : w328335 × w755983) η => ∀ L ∈ y.2.2.1, ∃ U ∈ L, ¬ ev y.1.1.1.1 U η = 0 :=
    hD.all (l := fun y : w328335 × w755983 => y.2.2.1) (hD.any (l := fun p : (w328335 × w755983) × List v107705 => p.2)
      (w628447 hT (w961933 hT (n := fun q : ((w328335 × w755983) × List v107705) × v107705 => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).2 snd) (fst.comp (snd.comp snd))
  have hc : v750849 fun (y : w328335 × w755983) η => ∀ c ∈ y.2.1, ¬ c.v225906 y.1.1.1.1 y.1.1.2.1 η :=
    hD.all (l := fun y : w328335 × w755983 => y.2.1) (hD.comp hV.1.2
      (f := fun p : (w328335 × w755983) × w838412 => ((p.1.1.1.1.1, p.1.1.1.2.1), p.2))
      (v := fun p : ((w328335 × w755983) × w838412) × ℕ => p.2) (((hN.comp fst).pair (w414016.comp fst)).pair snd) snd)
      (fst.comp snd)
  exact hD.and (w606972 hD hV) (hD.and hU hc)

lemma w154460 (hD : w717639) (hT : w032250) (hV : w839236) :
    v750849 fun (y : w328335 × w755983) x => w098644 y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x := by
  have hN : Computable fun y : w328335 × w755983 => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hS : v750849 fun (y : w328335 × w755983) x => v922859 y.1.1.1.2 x :=
    ⟨fun y => y.1.1.1.2, snd.comp (fst.comp (fst.comp fst)), fun _ _ => Iff.rfl⟩
  have hU : v750849 fun (y : w328335 × w755983) x => ∃ L ∈ y.2.2.1, ∀ U ∈ L, ev y.1.1.1.1 U x = 0 :=
    hD.any (l := fun y : w328335 × w755983 => y.2.2.1) (hD.all (l := fun p : (w328335 × w755983) × List v107705 => p.2)
      (w628447 hT (w961933 hT (n := fun q : ((w328335 × w755983) × List v107705) × v107705 => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).1 snd) (fst.comp (snd.comp snd))
  exact hD.and hS (hD.and (w606972 hD hV) hU)

lemma w103606 (hC : w173926) (w742565 : w323431) (hD : w717639) (hT : w032250) (hE : w200664)
    (w132949 : w423857) (hV : w839236) {σ : List ℕ × w838412 → ℕ} (hσ : Computable σ) :
    REPred fun z : w328335 => ∃ w : w755983, w895908 σ (z, w) := by
  have w414016 : Computable fun y : w328335 × w755983 => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hs : Computable fun y : w328335 × w755983 => y.1.2 := snd.comp fst
  have w058356 : Computable fun y : w328335 × w755983 => y.2.2.2 := snd.comp (snd.comp snd)
  obtain ⟨_, hle⟩ := Primrec.nat_le
  obtain ⟨_, hlt⟩ := Primrec.nat_lt
  have h1 : REPred fun y : w328335 × w755983 => ∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2 :=
    hE.all (l := fun y : w328335 × w755983 => y.2.1)
      (P := fun p : (w328335 × w755983) × w838412 => σ (p.1.1.1.2.1, p.2) ≤ p.1.1.2) (ComputablePred.to_re ⟨inferInstance,
      (hle.to_comp.comp ((hσ.comp ((w414016.comp fst).pair snd)).pair (hs.comp fst))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩) (fst.comp snd)
  have h2 : REPred fun y : w328335 × w755983 => size y.2.2.2 ≤ y.1.2 :=
    ComputablePred.to_re (p := fun y : w328335 × w755983 => size y.2.2.2 ≤ y.1.2) ⟨inferInstance, (hle.to_comp.comp ((w742565.size.comp w058356).pair hs)).of_eq
      fun _ => decide_eq_decide.2 Iff.rfl⟩
  have w343024 : w557926 fun y : w328335 × w755983 =>
      y.2.2.2.val (v918387 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    have hlt' : ComputablePred fun p : (w328335 × w755983) × ℕ => p.2 < p.1.1.1.2.1.length :=
      ⟨inferInstance, (hlt.to_comp.comp (snd.pair (list_length.comp (w414016.comp fst)))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩
    obtain ⟨c, hc, w144612⟩ := w742565.subst (p := fun y : w328335 × w755983 => y.2.2.2.val X) ⟨fun y => y.2.2.2, w058356, fun _ => rfl⟩
      (w742565.ite hlt' (w742565.var (f := fun p : (w328335 × w755983) × ℕ => p.2) snd) (w742565.int (f := fun _ => (0 : ℤ)) (const 0)))
    refine ⟨c, hc, fun y => (w144612 y).trans ?_⟩
    have key := (hC y.2.2.2 []).2.2.2.2.2.1 (MvPolynomial ℕ ℤ) (v918387 (List.range y.1.1.2.1.length) X)
    dsimp only
    rw [key]
    congr 2
    funext i
    rw [w757863]
    simp
  have h3 : REPred fun y : w328335 × w755983 =>
      ¬ y.2.2.2.val (v918387 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
    ComputablePred.to_re (w742565.isZero w343024).not
  have h4 := (w132949 _ _ (w825399 hD hT hV)).2 _ w414016
  have h5 := (w132949 _ _ (hD.and (w154460 hD hT hV) (w628447 hT (w881087 hT w414016 w058356)).2)).1
  exact hE.ex (hE.and h1 (hE.and h2 (hE.and h3 (hE.and h4 h5))))

end w124432

end w439130.w824234
