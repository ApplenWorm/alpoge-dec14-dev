module
public import P.M64718

@[expose] public section

namespace w357961.v810778.w047098
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G w865836 w536022 L Y X : Type} [Fintype H] [Fintype G] [Fintype w865836] [Fintype w536022] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def w962155 (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (v133105 fl v p.1, p.2)) : ℤ)

lemma w821625 {Λ : Type} {M : ℕ} {w399631 : DecidableEq H} {w514551 : Fintype (H × G)}
    {w532452 : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @w262327 H (H × G) _ w399631 w514551 w532452 (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (w993397 : (L → F) → Λ) : w962155 Y fl (fun y v => w993397 fun l => y (v, l)) t := by
  obtain rfl : w514551 = instFintypeProd H G := Subsingleton.elim _ _
  obtain ⟨A, h1, h2⟩ := h
  have w679729 : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v l w => A v (w993397 l) fun p => w679729 fun q => w ((decide (p.1 ≠ v), p.2), q), fun y => ?_⟩
  rw [h2]
  symm
  convert Fintype.sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => w679729)) _ _ fun u => ?_
  refine Finset.prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ fun ⟨a, g⟩ ⟨b, hb⟩ => ?_)
  show w679729 _ = w679729 _
  congr 2; funext q
  by_cases ha : a = v
  · simp [v133105, ha]
  · cases b
    · exact absurd hb ha
    · simp only [Bool.cond_true] at hb
      subst hb
      simp [v133105, ha]

lemma w724286 (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : w654877) * mono j (1, a) := by
  rw [mono, mono, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]; simp
lemma w569029 (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : w654877) := by
  rw [mono, AddMonoidAlgebra.intCast_def, Finsupp.single_zero]; rfl
def w524161 (p : Prop) : SignType := if p then 1 else 0
lemma w603061 (j : ℕ) (p : Prop) : mono j (w524161 p, 0) = v777704 p := by
  rw [w569029, w524161, v777704]; split_ifs <;> simp
lemma w580961 {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]; split_ifs; exacts [hg _, he _]

variable (B : w036615 X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : w053045 J z ↪ (w536022 → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def w017924 (u : (w559729 ⊕ w536022) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (v379607 nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (w524161 (I (toX fun p => u (.inr p))), 0) fun d => B.v219170 lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def w749802 (v : H) (u : (w559729 ⊕ w536022) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (v379607 nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (w524161 (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma w688910 {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(w017924 lo hi B I toX nm u).2| ≤ D := by
  unfold w017924; split_ifs
  · refine w580961 (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2; fin_cases c <;> simp [w036615.v219170] <;> rw [abs_le] <;> constructor <;> omega
  · simp
lemma w031697 {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(w749802 B nm v₀ A v u).2| ≤ D := by
  refine w580961 (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
  rintro (j | _)
  · dsimp only [Sum.elim_inl]; split_ifs
    · simpa using h j
    · simp
  · simp

def w743424 (j : ℕ) : w862380 H G w536022 L Y where
  w842519 u := mono j (w017924 lo hi B I toX nm u)
  w934137 v u := mono j (w749802 B nm v₀ A v u)
  good c y h := by simp [w017924, h, w569029]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (v133105 fl v p.1, p.2)) : ℤ))

include hA in
lemma w865056 (j : ℕ) (st : w053045 J z) (y : H × L → F) :
    ∑ u, (w743424 lo hi B I toX nm v₀ A j).w683382 fl (v379607 nm st) y u = B.term lo hi j I (toX y) st := by
  have hinj := w320785 nm
  rcases st with i | o
  · have hf : ¬ v379607 nm (.inl i) fail = 1 := by rw [w319289]; simp [v347674]
    simp only [w862380.w683382, w743424, w017924, w749802, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply]
    rw [w569029]
    simp_rw [w724286 _ (A i _ _ _)]
    simp_rw [Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single v₀ (fun v _ w573381 => by simp [w573381, w569029]) (by simp)]
    simp [w036615.term, ← Finset.sum_mul, hA]
  · have hf : v379607 nm (.inr o) fail = 1 := by rw [w319289]; simp [v347674]
    simp only [w862380.w683382, w743424, w017924, w749802, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply, w603061]
    rw [← Finset.mul_sum]
    have h1 : ∑ u : (H × G) × Y → F, ∏ v, (v777704 (∀ p : (Bool × G) × Y, u (v133105 fl v p.1, p.2) = 0) : w654877) = 1 := by
      simp_rw [w781523]
      rw [w828571 (p := True) (fun _ _ => trivial) fun _ => ⟨0, fun _ _ => rfl, fun u hu => ?_⟩, w841908]
      funext ⟨⟨a, g⟩, w⟩
      exact hu a ((false, g), w)
    rw [h1, mul_one]
    rcases o with _ | d
    · exact w603061 _ _
    · rfl

lemma w925886 (j : ℕ) {c : w559729 ⊕ w536022 → F} (hc : ¬ ∃ st, v379607 nm st = c) (y : H × L → F) :
    ∑ u, (w743424 lo hi B I toX nm v₀ A j).w683382 fl c y u = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [w862380.w683382, Finset.prod_eq_zero (Finset.mem_univ v₀), mul_zero]
  simp only [w743424, w749802, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc, w569029]; simp

include hA in
lemma w982434 (j : ℕ) (s : w599270) (x : w865836 → H × L → F) :
    (w743424 lo hi B I toX nm v₀ A j).w917848 fl κ s x = B.v333374 lo hi j κ I (fun b => toX (x b)) s := by
  rw [w862380.w917848, w059663 nm s _ fun b c hc => w925886 (hc := hc) ..]
  exact Finset.sum_congr rfl fun st _ => congrArg _ (Finset.prod_congr rfl fun b _ => w865056 (hA := hA) ..)

end
end w357961.v810778.w047098
