module

public import P.M55962
public import P.M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w145762
open v747052 v747052.Sub
universe u
variable {R : Type} [CommRing R] {M : w924590.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w314374 {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))

variable (M) in
def v725453 (A B : ℕ → M.tov747052.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.tov747052.Sub ι}

theorem w249909 (h : ∀ q, ∃ q', A q' ≤ B q) : v725453 M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.w644840 hq).le)

theorem w698972 {A' B' : ℕ → M.tov747052.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : v725453 M A B = v725453 M A' B' :=
  iSup_congr fun q => w314374 (fun _ _ h => M.w473026 (hA h) _)
    (fun _ _ h => M.w473026 (hA' h) _) q (h q)

theorem w456071 (A B C : ℕ → M.tov747052.Sub ι) : v725453 M A C ≤ v725453 M A B + v725453 M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.w668624 _ _ _)

theorem w969921 (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : v725453 M A C = v725453 M A B + v725453 M B C := by
  refine le_antisymm (w456071 A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.w895721 _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.w895721 _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq : q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.w473026 (hA (le_max_right q n)) _))
  rw [← M.w899563 (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q) : C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.w961613]
  exact add_le_add (M.w473026 le_sup_left _)
    (M.w473026 (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)

variable {P : ℕ → M.tov747052.Sub Unit} (hP : Antitone P)

theorem w066950 : w433160 (v956908 hP) fun S T => v725453 M (tow hP S) (tow hP T) where
  w644840 h := w249909 fun q => ⟨q, w439133 hP h q⟩
  w961613 S T := w698972 (w745775 hP S).anti (w745775 hP S).anti fun q q' h => by
    rw [w375624]
    exact M.v518576 (by rw [← inf_assoc, inf_eq_left.2 ((w745775 hP S).anti h)])
  rel_add {_ _ S T U} h h' := w969921 (w745775 hP S).anti (w745775 hP T).anti (w745775 hP U).anti
    (w439133 hP h) (w439133 hP h')
  rel_map t S T := w698972 (w745775 hP _).anti (w745775 hP S).anti fun q q' h => by
    rw [w819820, w241576, sup_comm, M.w513545 ((w745775 hP T).anti h), M.v817723]

variable (M P) in
structure v208099 where
  N : w961244.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.tov747052.Sub ι) → N.tov747052.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.tov747052.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = v725453 M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.tov747052.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.tov747052.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.tov747052.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.tov747052.Sub ι}, w505237 P A → w505237 P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.tov747052.Sub κ}, w505237 P B →
    lim (fun q => (B q).v663963 t) = (lim B).v663963 t

open Classical in
def mk' (A : ℕ → M.tov747052.Sub ι) : (v956908 hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem w325680 (hA : Antitone A) : (mk' hP A).1 = w122806 P A := by rw [mk', dite_eq_left hA]; rfl

include hP in
theorem v153612 : Nonempty (v208099 M P) := by
  obtain ⟨N, φ, hφ⟩ := (w924590.v376620 _ _ (w066950 hP)).w149056
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (w698972 (w745775 hP _).anti hA fun q q' h => ?_)
    rw [w239539 hP (w325680 hP hA).symm, w239539 hP (w325680 hP hB).symm, sup_comm,
      M.w513545 ((w671133 (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.w696044]
    exact congrArg _ (Subtype.ext ((w325680 hP antitone_const).trans (w123403 P)))
  · intro ι _ A B hA hB
    rw [← φ.w107827]
    refine congrArg _ (Subtype.ext ?_)
    rw [v836936, w325680 hP hA, w325680 hP hB, ← w499040]
    exact w325680 hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.w169061]
    refine congrArg _ (Subtype.ext ?_)
    rw [v279948, w325680 hP hA, w325680 hP fun _ _ h => v146988 t (hA h), w177720]
  · intro ι _ A B hA hB
    rw [← φ.w102243]
    refine congrArg _ (Subtype.ext ?_)
    rw [v105341, w325680 hP hA.anti, w325680 hP hB.anti, w325680 hP (hA.v467638 hB).anti, w175940 hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.w884161]
    refine congrArg _ (Subtype.ext ?_)
    rw [w790898, w325680 hP hB.anti, w325680 hP (hB.v663963 t).anti, w002384 t hB]

namespace v208099
variable (r : v208099 M P)

theorem v414092 (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem w232893 (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀ : ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.w644840 h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.w473026 (hA h) _

theorem v240377 (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (w249909 h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.v240377 hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem w306640 (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.v240377 hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.v240377 hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)

include hP in
theorem w914642 (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.v240377 (w518117 hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (w518117 hP hA).anti fun _ => le_sup_left)
end v208099

end w357961.w145762
