module

public import P.M08845

@[expose] public section

namespace w357961.v810778.w787142
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev w559729 (J : Type) (x : ℕ) := J ⊕ w227138 x × J × Bool
abbrev v191352 (J : Type) (x w : ℕ) := J × (w018871 x w ⊕ w681938 x w) ⊕ Bool × w559729 J x
abbrev v011509 (J T : Type) (x w : ℕ) := w227138 x × w468266 J T x w ⊕ Bool × w559729 J x
abbrev w091238 (J w613442 T : Type) (x w : ℕ) := (w040886 J w613442 x w ⊕ v191352 J x w) ⊕ v011509 J T x w
abbrev w031389 (J : Type) (x : ℕ) := Option (w492462 x) × J ⊕ w227138 x × J × w426015 (x + 1)
abbrev w536022 (J w613442 : Type) (x : ℕ) :=
  (J × (Bool ⊕ w613442) ⊕ J × w704268 x) ⊕ w227138 x × J × w426015 (x + 1) ⊕ Bool × w559729 J x ⊕ Bool × w559729 J x

variable {x w D i s u m : ℕ} {p : w049791} {J w613442 T T' : Type} [Fintype J] [Fintype w613442] [Fintype T] [Fintype T']
  (A : w617791 x w) (w859874 : w547491 J w613442 T x w) (w368920 : w613442 ↪ T) (em : w704268 x ↪ Fin w) (e : (Option (w492462 x) ⊕ w227138 x) ⊕ T ↪ T')

def w775123 (c : J → Bool ⊕ w613442 → F) (m : J → w704268 x → F) (q : Bool × w559729 J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def w387315 (Y : w227138 x → w468266 J T x w → F) (q : Bool × w559729 J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def w656333 (z : w040886 J w613442 x w → F) (a : v191352 J x w → F) : w654877 :=
  v777704 ((fun q => a (.inr q)) = w775123 (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def w857780 (z : w040886 J w613442 x w → F) (a : v191352 J x w → F) : w654877 :=
  w656333 z a * w459039 A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def w169090 (z : w091238 J w613442 T x w → F) : w654877 :=
  v777704 ((fun q => z (.inr (.inr q))) = w387315 fun κ k => z (.inr (.inl (κ, k)))) *
    (w656333 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      v394223 A w859874 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def w861984 (z : w091238 J w613442 T x w → F) (q : w031389 J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => v754230 w368920 em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def v153280 (z : w091238 J w613442 T x w → F) : w031389 J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  v908000 e (Sum.map Prod.fst Prod.fst) (w861984 w368920 em z)
def w164165 : w536022 J w613442 x → w091238 J w613442 T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma w498850 (z : w091238 J w613442 T x w → F) : w682678 (v153280 w368920 em e z) = w550917 w368920 em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) := w964351 e _

lemma w410996 (c : J → Bool ⊕ w613442 → F) (m : J → w704268 x → F) (b : Bool) :
    wt (fun j => w775123 c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [w377246]; exact congrArg (_ + ·) w502403
lemma w717654 (Y : w227138 x → w468266 J T x w → F) (b : Bool) : wt (fun j => w387315 Y (b, j)) = ∑ κ, w876548 (Y κ) b := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  rw [w377246, w254539]
  simp only [w387315, Sum.elim_inl, Sum.elim_inr, w502403, zero_add]
  simp only [wt, w876548, k]

variable {A}
lemma w660669 (h0 : w773527 A) (h1 : w359708 A) (h2 : w672336 A D i p) :
    v860484 D i p (card J) 0 (fun z : w040886 J w613442 x w → F => w682678 (fun j => z (.inl j)) *
      v777704 (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (w857780 A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine w326425 (f' := fun (z : w040886 J w613442 x w → F) v => w459039 A (fun j k => z (.inl (j, .inl k)))
    (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) fun j k => v (j, k))
    (g := fun (z : w040886 J w613442 x w → F) v => w775123 (fun j k => z (.inl (j, .inl k))) fun j k => v (j, .inl (.inl k)))
    (w742343 fun z => ?_)
  refine (w208837 h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [w702952, w781523, Prod.forall (α := J)]; rfl
  · simp only [w410996]
    exact w058609 fun v : J → w018871 x w ⊕ w681938 x w → F =>
      v777704 ((fun b => wt fun j => v j (v347674 b) * z (.inl (j, .inl (.inl false)))) = k) * w459039 A _ _ _ v

lemma w399367 (h1 : w359708 A) (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : w320810 w859874 D (i + 1) p u m) :
    v860484 D (i + 1) p (card (w227138 x) * u) (card J * (2 * s) + card (w227138 x) * m)
      (fun z : (w040886 J w613442 x w → F) × (v191352 J x w → F) => w857780 A z.1 z.2)
      (fun z a => w169090 A w859874 (Sum.elim (Sum.elim z.1 z.2) a) * w682678 (v153280 w368920 em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [w169090, w498850, mul_assoc]
  refine w326425 (f' := fun (z : (w040886 J w613442 x w → F) × (v191352 J x w → F)) (Y : w227138 x × w468266 J T x w → F) => w656333 z.1 z.2 *
    (v394223 A w859874 (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => Y (κ, k)) * w550917 w368920 em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k)))
      fun κ k => Y (κ, k))) (g := fun _ Y => w387315 fun κ k => Y (κ, k)) (w742343 fun z => ?_)
  refine ((v450570 (m' := 0) (w422105 w859874 w368920 em h1 hA h3 fun j k => z.2 (.inl (j, k))) (fun _ => w656333 z.1 z.2)
    (fun _ => (w849728.v777704 _).f670928) fun _ => by simpa [w656333] using w345654 _).mono le_rfl (zero_add _).le).congr
    (fun _ => rfl) fun _ k => ?_
  simp only [w717654]
  exact w058609 fun Y : w227138 x → w468266 J T x w → F => v777704 ((fun b => ∑ κ, w876548 (Y κ) b) = k) *
    (w656333 z.1 z.2 * (v394223 A w859874 _ _ _ _ _ Y * w550917 w368920 em _ _ Y))

lemma w007665 (z z' : w091238 J w613442 T x w → F) (h : (fun q => z (w164165 q)) = fun q => z' (w164165 q)) :
    (∀ j, v153280 w368920 em e z (j, .inl (.inl true)) = v153280 w368920 em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have h := congrFun h
  refine ⟨?_, fun c j => ⟨h (.inr (.inr (.inl (c, j)))), h (.inr (.inr (.inr (c, j))))⟩⟩
  rintro (⟨_ | r, j⟩ | q)
  exacts [h (.inl (.inl (j, .inl true))), h (.inl (.inr (j, .inl r))), h (.inr (.inl q))]

end
end w357961.v810778.w787142
