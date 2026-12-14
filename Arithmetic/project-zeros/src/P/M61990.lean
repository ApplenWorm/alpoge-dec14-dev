module

public import P.M66759

@[expose] public section

namespace w357961.v810778.w787142
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J w613442 T T' : Type} [Fintype J] [Fintype w613442] [Fintype T] [Fintype T']
  {A : w617791 x w} (w859874 : w547491 J w613442 T x w) (w368920 : w613442 ↪ T) (em : w704268 x ↪ Fin w)
  (e : (Option (w492462 x) ⊕ w227138 x) ⊕ T ↪ T')

def w746213 : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ w613442) → F), w071100 (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, w859874 κ (Sum.elim (Sum.elim c z) y) * w682678 y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def w387164 (m : J → w704268 x → F) (θ : J → w492462 x × Fin w → F) (σ : J × w681938 x w → F)
    (f : Bool × w559729 J x → F) : v191352 J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def w839721 (Y : w227138 x → w468266 J T x w → F) (f : Bool × w559729 J x → F) : v011509 J T x w → F :=
  Sum.elim (fun q => Y q.1 q.2) f

lemma w609886 (G : (v191352 J x w → F) → w654877) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (w387164 m θ σ f) := by
  exact (Fintype.sum_equiv ⟨fun p : (J → w704268 x → F) × (J × w681938 x w → F) × (J → w492462 x × Fin w → F) ×
      (Bool × w559729 J x → F) => w387164 p.1 p.2.2.1 p.2.1 p.2.2.2,
      fun a => (fun j k => a (.inl (j, .inl (.inl k))), fun q => a (.inl (q.1, .inr q.2)),
        fun j k => a (.inl (j, .inl (.inr k))), fun q => a (.inr q)),
      fun _ => rfl, fun a => funext fun q => by rcases q with ⟨j, (k | k) | k⟩ | q <;> rfl⟩ _ G
      fun _ => rfl).symm.trans (by simp only [Fintype.sum_prod_type]; rfl)
lemma w475051 (G : (v011509 J T x w → F) → w654877) : ∑ a, G a = ∑ Y, ∑ f, G (w839721 Y f) :=
  (w995779 G).trans (w058609 fun Y => ∑ f, G (w839721 Y f))

lemma w510315 (h1 : w359708 A) (z : w091238 J w613442 T x w → F) : w169090 A w859874 z * w682678 (v153280 w368920 em e z) =
    v777704 ((fun q => z (.inr (.inr q))) = w387315 fun κ k => z (.inr (.inl (κ, k)))) *
    (w656333 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (v777704 (w071100 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (w762674 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j,
          .inl k))))) *
      w389865 A (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2)))))
        (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, v159054 w859874 (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        w682678 fun k => z (.inr (.inl (κ, k))))) := by
  rw [w169090, w498850, mul_assoc, mul_assoc, w154321 w859874 w368920 em h1]

structure w383403 (c : J → Bool ⊕ w613442 → F) (m : J → w704268 x → F) (Y : w227138 x → w468266 J T x w → F)
    (f₁ f₂ : Bool × w559729 J x → F) : Prop where
  w985925 : w071100 c
  ok : ∀ j, w268656 (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (w762674 c j)
  one : f₁ = w775123 c m
  two : f₂ = w387315 Y
  tr : ∃ σ, ∀ κ, v159054 w859874 c m σ κ (Y κ) * w682678 (Y κ) ≠ 0

lemma w911722 (h1 : w359708 A) {z : w091238 J w613442 T x w → F} (h : w169090 A w859874 z * w682678 (v153280 w368920 em e z) ≠ 0) :
    w383403 w859874 (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
      (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q))))
      fun q => z (.inr (.inr q)) := by
  rw [w510315 w859874 w368920 em e h1] at h
  simp only [mul_ne_zero_iff] at h
  obtain ⟨h₂, h₁, ⟨w573381, hΦ⟩, hP⟩ := h
  have w573381 := w703454 w573381
  exact ⟨w573381.1, fun j => (w024482 h1 hΦ j).1, fun j => funext fun k => congrFun (w573381.2 j) (.inl k),
    w703454 h₁,
    w703454 h₂, _, fun κ => prod_ne_zero_iff.1 hP κ (mem_univ _)⟩

lemma w383403.w097470 (h4 : w746213 w859874) {c : J → Bool ⊕ w613442 → F} {m : J → w704268 x → F}
    {Y Y' : w227138 x → w468266 J T x w → F} {f₁ f₂} (h : w383403 w859874 c m Y f₁ f₂) {σ}
    (h' : ∀ κ, w787142.v159054 w859874 c m σ κ (Y' κ) * w682678 (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = w387315 Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]; funext ⟨b, q⟩
  rcases q with j | ⟨κ, j, r⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (w200995 (L := Unit) (w315304 c h.w985925) h.ok h.eq κ).1
  show Y κ _ * Y κ _ = Y' κ _ * Y' κ _
  rw [a, hρ _ _ (h₀ κ) (j, r, b), hρ _ _ (h' κ) (j, r, b)]

lemma w442961 (h1 : w359708 A) (h4 : w746213 w859874) {z₀ : w091238 J w613442 T x w → F}
    (h : w169090 A w859874 z₀ * w682678 (v153280 w368920 em e z₀) ≠ 0)
    (z : w040886 J w613442 x w → F) :
    ∑ a₁, ∑ a₂, v777704 ((fun q => Sum.elim (Sum.elim z a₁) a₂ (w164165 q)) = fun q => z₀ (w164165 q)) *
      (w169090 A w859874 (Sum.elim (Sum.elim z a₁) a₂) * w682678 (v153280 w368920 em e (Sum.elim (Sum.elim z a₁) a₂))) =
    v777704 ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A w859874 (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := w911722 w859874 w368920 em e h1 h
  have key : ∀ m θ σ f₁ (Y : w227138 x → w468266 J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (w387164 m θ σ f₁)) (w839721 Y f₂) (w164165 q)) = fun q => z₀ (w164165 q)) ↔
      f₂ = (fun q => z₀ (.inr (.inr q))) ∧
      f₁ = (fun q => z₀ (.inl (.inr (.inr q)))) ∧
      m = (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      (fun j k => z (.inl (j, .inl k))) = (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ p, Y κ (p, .inl (.inl true)) = z₀ (.inr (.inl (κ, p, .inl (.inl true)))) := by
    intros
    simp only [funext_iff, Sum.forall, Prod.forall, w164165, w387164, w839721, Sum.elim_inl, Sum.elim_inr]
    tauto
  simp only [w609886, w475051, key]
  simp only [w510315 w859874 w368920 em e h1, Sum.elim_inl, Sum.elim_inr, w387164, w839721, w656333]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  · simp only [hc, ← w123454, mul_assoc, ← mul_sum, w967944, w841908, one_mul, Core]
    refine sum_congr rfl fun σ _ => ?_
    rw [← w763400, sum_mul_sum]
    refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
    rw [prod_mul_distrib (f := fun _ => v777704 _), w781523, w147641 L.one, w147641 L.w985925,
      w279204 (forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j)))]
    by_cases a : ∀ κ p, Y κ (p, .inl (.inl true)) = z₀ (.inr (.inl (κ, p, .inl (.inl true))))
    · rcases eq_or_ne (∏ κ, v159054 w859874 c m (fun j k => σ (j, k)) κ (Y κ) * w682678 (Y κ)) 0 with n | n
      · simp only [n, mul_zero]
      rw [w147641 (L.w097470 w859874 h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]; ring
    · simp only [w689352 a, zero_mul, mul_zero]
  · simp only [hc, false_and, and_false, w864118, zero_mul, sum_const_zero]

lemma w709572 (h0 : w773527 A) (h1 : w359708 A) (h2 : w562549 A) (h3 : w143642 w859874 γ) (h4 : w746213 w859874)
    (ν : w536022 J w613442 x → F)
    (h : Bool) : v468098 (Sum.elim (fun _ => false) fun q : Bool × J × w433119 x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ +
        ∑ κ, w464261 x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : w040886 J w613442 x w → F => ∑ a₁, ∑ a₂,
        v777704 ((fun q => Sum.elim (Sum.elim z a₁) a₂ (w164165 q)) = ν) *
        (w169090 A w859874 (Sum.elim (Sum.elim z a₁) a₂) *
          w682678 (v153280 w368920 em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases hν : ∃ z₀ : w091238 J w613442 T x w → F, (fun q => z₀ (w164165 q)) = ν ∧
    w169090 A w859874 z₀ * w682678 (v153280 w368920 em e z₀) ≠ 0
  · obtain ⟨z₀, rfl, hz⟩ := hν
    have L := w911722 w859874 w368920 em e h1 hz
    refine (((v468098.v807956 (T := fun z : w040886 J w613442 x w → F => v777704 ((fun j k => z (.inl (j, .inl k))) =
      fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))) false fun z z' H => ?_).mul
      (w578956 h0 h2 h3 L.w985925 L.ok L.eq
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
      (zero_add _).le).congr fun z => w442961 w859874 w368920 em e h1 h4 hz z
    exact congrArg (fun c => v777704 (c = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))))
      (funext₂ fun j k => H _ rfl)
  · refine v468098.v665726.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => ?_
    by_contra H
    exact hν ⟨Sum.elim (Sum.elim z a₁) a₂, w703454 (left_ne_zero_of_mul H), right_ne_zero_of_mul H⟩

end
end w357961.v810778.w787142
