module
public import P.M33884
public import P.M88228

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w145762
open v747052 v747052.Sub
universe u
variable {R : Type} [CommRing R] {N : w738040.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def v929462 (q : ℕ) : N.tov747052.Sub Unit := N.w206993 q Unit

theorem w019171 : Antitone (v929462 N) := fun _ _ hpq => w135178 (Nat.cast_le.2 hpq)

@[simp] theorem w936400 (q : ℕ) : (v929462 N q).pow ι = N.w206993 q ι := w075624 _

def v024065 (B : N.tov747052.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.w206993 q ι) B) atTop (𝓝 0)

theorem w394171 (h : N.w733139) {B : N.tov747052.Sub ι} (hB : B ∈ N.L ι) : v024065 B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (fun _ => zero_le) fun _ => le_add_self

theorem v024065.v663963 {B : N.tov747052.Sub κ} (hB : v024065 B) (t : Matrix κ ι R) : v024065 (B.v663963 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => zero_le) fun q => ?_
  dsimp only
  rw [← N.rel_map, N.tow924590.w899563]
  exact N.tow924590.w473026 (w627918 t _) B

theorem v024065.w305471 {B : N.tov747052.Sub ι} (hB : v024065 B) : N.w623087 atTop (fun q : ℕ => B ⊔ N.w206993 q ι) fun _ => B :=
  (w924590.w623087.v558824 (.of_forall fun _ => le_rfl)).v281426 (show N.w623087 atTop (fun q : ℕ => N.w206993 q ι) _ from hB)

variable (r : v208099 N.tow924590 (v929462 N)) {A B : N.tov747052.Sub ι} {C : N.tov747052.Sub κ}

def v602423 (A : N.tov747052.Sub ι) : r.N.tov747052.Sub ι := r.lim fun _ => A

theorem w597429 : v602423 r (⊥ : N.tov747052.Sub ι) = ⊥ := r.bot ι

theorem w947399 (A B : N.tov747052.Sub ι) : v602423 r (A ⊔ B) = v602423 r A ⊔ v602423 r B :=
    r.sup antitone_const antitone_const

theorem w740863 (t : Matrix κ ι R) (A : N.tov747052.Sub ι) : v602423 r (A.map t) = (v602423 r A).map t :=
    r.map t antitone_const

theorem w470739 (h : A ≤ B) : v602423 r A ≤ v602423 r B := r.mono antitone_const antitone_const fun _ => h

private theorem w941037 {J : Type} (s : Finset J) (f : J → N.tov747052.Sub ι) :
    v602423 r (s.sup f) = s.sup fun j => v602423 r (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; exact w597429 r
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, w947399, ih]

theorem w170868 (U : N.tov747052.Sub Unit) : v602423 r (U.pow ι) = (v602423 r U).pow ι := by
  rw [w362738, w362738, w941037]
  simp only [w740863]

theorem w330444 (A : N.tov747052.Sub ι) (C : N.tov747052.Sub κ) : v602423 r (A.w530411 C) =
    (v602423 r A).w530411 (v602423 r C) := by
  classical
  rw [w416296, w416296, w947399, w740863, w740863]

theorem w058638 (A : N.tov747052.Sub ι) : w505237 (v929462 N) fun q => A ⊔ (v929462 N q).pow ι :=
  w518117 w019171 antitone_const

theorem w814353 (A : N.tov747052.Sub ι) : v602423 r A = r.lim fun q => A ⊔ (v929462 N q).pow ι :=
  (r.w914642 w019171 antitone_const).symm

theorem w974461 (A : N.tov747052.Sub ι) (hB : v024065 B) : r.N.rel (v602423 r A) (v602423 r B) = N.rel A B := by
  simp only [v602423]
  rw [r.rel antitone_const antitone_const, v725453]
  simp only [iInf_const, w936400]
  set S := ⨆ q : ℕ, N.rel A (B ⊔ N.w206993 q ι)
  refine le_antisymm (iSup_le fun _ => N.tow924590.w895721 A le_sup_left) ?_
  have lim : Tendsto (fun q : ℕ => S + N.rel (B ⊔ N.w206993 q ι) B) atTop (𝓝 S) := by
    simpa only [add_zero] using (show Tendsto (fun q : ℕ => N.rel (B ⊔ N.w206993 q ι) B) atTop (𝓝 0) from hB.w305471).const_add S
  exact ge_of_tendsto' lim fun q => (N.w668624 A (B ⊔ N.w206993 q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.w206993 q ι)) q) le_rfl)

theorem w673480 (hB : v024065 B) : v602423 r A ≤ v602423 r B ↔ A ≤ B :=
  ⟨fun hle => N.strict (by rw [← w974461 r A hB]; exact r.N.w644840 hle), w470739 r⟩

theorem w969137 (hA : v024065 A) (hB : v024065 B) : v602423 r (A ⊓ B) = v602423 r A ⊓ v602423 r B := by
  refine le_antisymm (le_inf (w470739 r inf_le_left) (w470739 r inf_le_right)) ?_
  have hT := (w058638 A).v467638 (w058638 B)
  rw [w814353 r A, w814353 r B, ← r.inf (w058638 A) (w058638 B)]
  refine r.v414092 hT.anti antitone_const fun q => ?_
  simp only [w936400]
  exact (hA.w305471.v467638 hB.w305471).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem w847158 (t : Matrix κ ι R) (hC : v024065 C) : v602423 r (C.v663963 t) = (v602423 r C).v663963 t := by
  have hT := (w058638 C).v663963 t
  rw [w814353 r C, ← r.comap t (w058638 C)]
  refine le_antisymm (r.mono antitone_const hT.anti fun _ => v698166 t le_sup_left) ?_
  refine r.v414092 hT.anti antitone_const fun q => ?_
  simp only [w936400]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC.w305471 (fun _ => zero_le) fun q' => ?_
  dsimp only
  refine (N.tow924590.w895721 _ le_sup_left).trans ?_
  rw [← N.rel_map]
  exact N.tow924590.w473026 (sup_le (v142627 t _) le_sup_left) _

variable (h : N.w733139)
include h

theorem w548713 (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    v602423 r (A ⊓ C.v663963 t) = v602423 r A ⊓ (v602423 r C).v663963 t := by
  rw [w969137 r (w394171 h hA) ((w394171 h hC).v663963 t), w847158 r t (w394171 h hC)]

omit h in
theorem w818047 : SupClosed (v602423 r '' (N.L ι : Set (N.tov747052.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨A ⊔ B, (N.L ι).sup_mem hA hB, w947399 r A B⟩

theorem w796197 : InfClosed (v602423 r '' (N.L ι : Set (N.tov747052.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨A ⊓ B, (N.L ι).inf_mem hA hB, w969137 r (w394171 h hA) (w394171 h hB)⟩

def w936059 (ι : Type) [Fintype ι] : Sublattice (r.N.tov747052.Sub ι) :=
  ⟨v602423 r '' (N.L ι : Set (N.tov747052.Sub ι)), w818047 r, w796197 r h⟩

theorem w735082 (hA : A ∈ N.L ι) : v602423 r A ∈ w936059 r h ι := ⟨A, hA, rfl⟩

theorem w301546 : Function.Surjective
    fun A : N.L ι => (⟨_, w735082 r h A.2⟩ : w936059 r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def w212638 (ι : Type) [Fintype ι] : N.L ι ≃o w936059 r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun A : N.L ι => (⟨_, w735082 r h A.2⟩ : w936059 r h ι))
    fun _ B => w673480 r (w394171 h B.2)) (w301546 r h)

@[simp] theorem w357068 (A : N.L ι) : (w212638 r h ι A).1 = v602423 r A.1 := rfl

def w211715 (s : ℝ) (ι : Type) [Fintype ι] : w936059 r h ι ≃o w936059 r h ι :=
  ((w212638 r h ι).symm.trans (N.shift s ι)).trans (w212638 r h ι)

theorem w377684 (s : ℝ) (A : N.L ι) : w211715 r h s ι (w212638 r h ι A) =
    w212638 r h ι (N.shift s ι A) := by
  rw [w211715, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem w282827 (s : ℝ) {S : w936059 r h ι} (A : N.L ι) (e : S.1 = v602423 r A.1) :
    (w211715 r h s ι S).1 = v602423 r (N.shift s ι A).1 := by
  obtain rfl : S = w212638 r h ι A := Subtype.ext e
  rw [w377684, w357068]

theorem w365687 (S : ℕ → r.N.tov747052.Sub ι) (T : r.N.tov747052.Sub ι) (hS : ∀ n, S n ∈ w936059 r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ w936059 r h ι := by
  have hS' : ∀ n, ∃ A ∈ N.L ι, v602423 r A = S n := hS
  choose a ha e using hS'
  have hrel : ∀ m n, N.rel (a m) (a n) ≤ r.N.rel (S m) T + r.N.rel T (S n) := fun m n => by
    rw [← w974461 r (a m) (w394171 h (ha n)), e, e]
    exact r.N.w668624 _ _ _
  obtain ⟨b, hb⟩ := w645728 (N := N) (fun n => ⟨a n, ha n⟩) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    show N.rel (a m) (a n) + N.rel (a n) (a m) < ε
    calc _ ≤ (r.N.rel (S m) T + r.N.rel T (S n)) + (r.N.rel (S n) T + r.N.rel T (S m)) :=
          add_le_add (hrel m n) (hrel n m)
      _ = (r.N.rel (S m) T + r.N.rel T (S m)) + (r.N.rel (S n) T + r.N.rel T (S n)) := by ring
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hk m hm) (hk n hn)
      _ = ε := ENNReal.add_halves ε
  have hb' : Tendsto (fun n => r.N.rel (S n) (v602423 r b.1) + r.N.rel (v602423 r b.1) (S n)) atTop (𝓝 0) :=
    hb.congr fun n => by rw [← e n, w974461 r _ (w394171 h b.2),
        w974461 r _ (w394171 h (ha n))]
  have hsum := lim.add hb'
  rw [add_zero] at hsum
  have w617143 : r.N.rel T (v602423 r b.1) = 0 := le_antisymm (ge_of_tendsto' hsum fun n =>
    (r.N.w668624 T (S n) _).trans (add_le_add le_add_self le_self_add)) zero_le
  have w020316 : r.N.rel (v602423 r b.1) T = 0 := le_antisymm (ge_of_tendsto' hsum fun n =>
    (r.N.w668624 _ (S n) T).trans ((add_le_add le_add_self le_self_add).trans_eq (add_comm _ _))) zero_le
  exact ⟨b.1, b.2, le_antisymm (r.N.strict w020316) (r.N.strict w617143)⟩

def norm : w738040.{u} R where
  tow961244 := r.N
  o := v602423 r N.o
  L ι _ := w936059 r h ι
  w217317 ι _ := ⟨_, N.w217317 ι, w170868 r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← w170868, w974461 r _ (w394171 h hA), w974461 r _ (w394171 h (N.w217317 ι))]
    exact N.fin A hA
  w911396 t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.w911396 t A hA B hB, w548713 r h t hA hB⟩
  w429455 t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.w429455 t A hA B hB, by rw [w947399, w740863]⟩
  map_mem' t s w082701 := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s w082701).1 A hA, w740863 r t A⟩,
      ⟨_, (N.map_mem' t s w082701).2 A hA, w847158 r s (w394171 h hA)⟩]
  w529293 := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.w529293 A hA B hB, w330444 r A B⟩
  closed := w365687 r h
  shift s ι _ := w211715 r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (w212638 r h ι).surjective S
    rw [w377684, w377684, w377684, N.shift_add]
  w067730 s ι _ S T := by
    obtain ⟨A, rfl⟩ := (w212638 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (w212638 r h ι).surjective T
    simp only [w377684, w357068]
    rw [w974461 r _ (w394171 h B.2), w974461 r _ (w394171 h (N.shift s ι B).2), N.w067730]
  w415033 s ι _ hs := by
    rw [w282827 r h s ⟨_, N.w217317 ι⟩ (w170868 r N.o).symm, ← w170868,
        w974461 r _ (w394171 h (N.w217317 ι))]
    exact ⟨w470739 r (N.w415033 s ι hs).1, (N.w415033 s ι hs).2⟩
  w939556 s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (w212638 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (w212638 r h κ).surjective T
    rw [w282827 r h s ⟨_, N.w429455 t A.1 A.2 B.1 B.2⟩
        (by dsimp only; rw [w947399, w740863]; rfl), N.w939556,
      w947399, w740863, w377684, w377684, w357068, w357068]
  w050510 s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (w212638 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (w212638 r h κ).surjective T
    rw [w282827 r h s ⟨_, N.w911396 t A.1 A.2 B.1 B.2⟩ (w548713 r h t A.2 B.2).symm,
        N.w050510,
      w548713 r h t (N.shift s ι A).2 (N.shift s κ B).2, w377684, w377684, w357068, w357068]
  w000929 s ι κ _ _ _ t t' w654578 S := by
    obtain ⟨A, rfl⟩ := (w212638 r h ι).surjective S
    rw [w282827 r h s ⟨_, (N.map_mem' t t' w654578).1 A.1 A.2⟩ (w740863 r t A.1).symm,
      w282827 r h s ⟨_, (N.map_mem' t t' w654578).2 A.1 A.2⟩ (w847158 r t' (w394171 h A.2)).symm,
      (N.w000929 s t t' w654578 A).1, (N.w000929 s t t' w654578 A).2, w740863,
      w847158 r t' (w394171 h (N.shift s ι A).2), w377684, w357068]
    exact ⟨rfl, rfl⟩
  w131193 s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (w212638 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (w212638 r h κ).surjective T
    rw [w282827 r h s ⟨_, N.w529293 A.1 A.2 B.1 B.2⟩ (w330444 r A.1 B.1).symm,
        N.w131193, w330444,
      w377684, w377684, w357068, w357068]

def v939934 : N.v463352 (norm r h) where
  e ι _ := w212638 r h ι
  rel _ _ _ B := w974461 r _ (w394171 h B.2)
  o _ _ := Subtype.ext (w170868 r N.o)
  shift s _ _ A := (w377684 r h s A).symm
  map t A _ _ := w740863 r t A.1
  w088030 t A B := w548713 r h t A.2 B.2
  w530411 A B := w330444 r A.1 B.1

end w357961.w145762
