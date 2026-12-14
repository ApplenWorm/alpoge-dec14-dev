module
public import P.M87576
public import P.M62551
public import P.M44888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w264789
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w883580 w883580.Field w920300.w541013.w415458

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w943147 {M : ℕ} (n746359 w523663 : ℕ) : Option (Fin M) → ℕ
  | none => n746359
  | some _ => w523663

instance w806670 {M n746359 w523663 : ℕ} [NeZero n746359] [NeZero w523663] :
    ∀ i : Option (Fin M), NeZero (w943147 (M := M) n746359 w523663 i)
  | none => ‹_›
  | some _ => ‹_›

def w117160 {D : Type} {M n746359 w523663 : ℕ} (U : w131897 → w778835 D n746359) (T : Fin M → w131897 → w778835 D w523663) :
    ∀ i : Option (Fin M), w131897 → w778835 D (w943147 n746359 w523663 i)
  | none => U
  | some k => T k

def w528900 (D : Type) (M n746359 w523663 : ℕ) :
    (w778835 D n746359 × (Fin M → w778835 D w523663)) ≃ ∀ i : Option (Fin M), w778835 D (w943147 n746359 w523663 i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

theorem w365964 {E : w541013 L} (F : E.w958371) {m m' : ℕ} {a b : w354910 L}
    (ha : E.w323743 m a F.q) (hb : E.w323743 m' b F.q₁) (X₀ : w131897 → w778835 E.w.D F.q)
    (w640087 : w369767 (fun ω => (X₀ ω, fun k => F.w220291 k ω))) (j : Fin F.M) :
    E.ℛ.w293067 a F.q X₀ ⊞₂ w381257 Finset.univ (fun k => E.ℛ.w293067 b F.q₁ (F.w220291 k)) =
      (E.ℛ.w293067 a F.q X₀ ⊞₂ E.ℛ.w293067 b F.q₁ (F.w220291 j)) ⊞₂
        w381257 (Finset.univ.erase j) (fun k => E.ℛ.w293067 b F.q₁ (F.w220291 k)) := by
  classical
  haveI := F.hq
  haveI := F.hq₁
  haveI : E.w.W.IsDense := E.w.tov166225.w175832
  let a' : Option (Fin F.M) → w354910 L := fun i => match i with
    | none => a
    | some _ => b
  let w689064 : ∀ i, w131897 → w778835 E.w.D (w943147 F.q F.q₁ i) := w117160 X₀ F.w220291
  have w513829 : w369767 fun ω i => w689064 i ω := by
    have h' := w523873 w640087 (w528900 E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := w834876.1 w513829
  have hx : ∀ i, w521195 (E.ℛ.w293067 (a' i) (w943147 F.q F.q₁ i) (w689064 i)) ∧
      v050344 (w689064 i) (E.ℛ.w293067 (a' i) (w943147 F.q F.q₁ i) (w689064 i)) := by
    intro i
    rcases i with _ | k
    · have hT : w733139 E.w E.sc E.w229224 E.B m a := ⟨ha.1, ha.2.1, E.g, E.w654594, E.w989337, ha.2.2.2.1⟩
      exact ⟨E.ℛ.w252960 X₀ hT ha.2.2.2.2 (hX'.1 none), E.ℛ.fix X₀ hT ha.2.2.2.2 (hX'.1 none)⟩
    · have hT : w733139 E.w E.sc E.w229224 E.B m' b := ⟨hb.1, hb.2.1, E.g, E.w654594, E.w989337, hb.2.2.2.1⟩
      exact ⟨E.ℛ.w252960 (F.w220291 k) hT hb.2.2.2.2 (hX'.1 (some k)),
        E.ℛ.fix (F.w220291 k) hT hb.2.2.2.2 (hX'.1 (some k))⟩
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 hX'.2 hx
  have ha0 : E.ℛ.w293067 a F.q X₀ ∈ 𝒦 := hmem none
  have w055743 : ∀ k, E.ℛ.w293067 b F.q₁ (F.w220291 k) ∈ 𝒦 := fun k => hmem (some k)
  have hj : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
  have hsplit : w381257 Finset.univ (fun k => E.ℛ.w293067 b F.q₁ (F.w220291 k)) =
      E.ℛ.w293067 b F.q₁ (F.w220291 j) ⊞₂ w381257 (Finset.univ.erase j) (fun k => E.ℛ.w293067 b F.q₁ (F.w220291 k)) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
    exact w665105 w209780 hj (fun i _ => w055743 i)
  rw [hsplit]
  exact (w062227.v084743 w209780 ha0 (w055743 j) (w883580.w517659 w209780 _ (fun i _ => w055743 i))).symm

end w920300.w541013.w264789

end
