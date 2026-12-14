module

public import P.M85926

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.v287214

variable {F F' : Flat} {I I' : Finset w656522} {r : w879198 (v735472 I × v735472 I') (v735472 I × v735472 I')}

abbrev w101453 (F F' : Flat) (I I' : Finset w656522) (r : w879198 (v735472 I × v735472 I') (v735472 I × v735472 I')) :
    Prop :=
  w180259 F (w542889 : Filter (ℕ × v061018)) 1 (fun c z => (w449032 F' I c.1 z).mul (w449032 F' I' c.2 z))
    (fun k z => (w002935 F I k.1 z).mul (w002935 F I' k.2 z)) r

theorem w733279 {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)]
    [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, v879065 (𝒜 σ)} {u' : C' → ∀ σ, v879065 (ℬ σ)} (h : w023300 𝒰 u) (h' : w023300 𝒰 u') :
    w023300 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [v879065.w540595, max_self] using (h c.1).max (h' c.2)

theorem w456710 (hm : w012116 F F') (hF : F.w735106) (hF' : F'.w735106) (I I' : Finset w656522) :
    ∃ r, w101453 F F' I I' r ∧ r.w633124 :=
  w564593 F w542889 one_pos _ _ (w733279 w592740 w592740)
    (w733279 w840086 w840086) fun c k => by
      obtain ⟨B, hB⟩ := w080356 hm hF hF' c.1 k.1
      obtain ⟨B', hB'⟩ := w080356 hm hF hF' c.2 k.2
      refine ⟨B * B', (hB.and hB').mono fun z hz => ?_⟩
      rw [w462091]
      exact mul_le_mul hz.1 hz.2 (w930260.w068577 ..) ((w930260.w068577 ..).trans hz.1)

theorem w101453.v388146 (hm : w012116 F F') (h : w101453 F F' I I' r) :
    w101453 F' F I I' r.v388146 := by
  intro ι κ _ _ b a m
  have h' := w180259.v388146 hm @h b a m
  simp only [w255152, w576484] at h'
  exact h'

theorem w101453.w495619 (hF : F.w735106) (h : w101453 F F' I I' r) {x : w142571 w656522} (hx : w338030 I x)
    (hσ : 0 < w894781 I x) (b : ℝ) (k : v735472 I') :
    r.w173425 (w200408 I x b, k) (w972127 I w142571.v665726, k) :=
  w180259.w495619 F one_pos @h w840086 (.of_forall fun z => (w990066 z).2)
    (by rw [w957936 hx hσ]; exact w191731 hF _) k

theorem w101453.w815144 (hF : F.w735106) (h : w101453 F F' I I' r) {x : w142571 w656522} (hx : w338030 I' x)
    (hσ : 0 < w894781 I' x) (b : ℝ) (k : v735472 I) :
    r.w173425 (k, w200408 I' x b) (k, w972127 I' w142571.v665726) :=
  w180259.w815144 F one_pos @h w840086 (.of_forall fun z => (w990066 z).2)
    (by rw [w957936 hx hσ]; exact w191731 hF _) k

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (w142571 w656522 × w142571 w656522)}
  {a : ι → Tag (w142571 w656522 × w142571 w656522)}

def w020101 (F : Flat) (I I' : Finset w656522) (b : κ → Tag (w142571 w656522 × w142571 w656522))
    (a : ι → Tag (w142571 w656522 × w142571 w656522)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (w482381 1 (fun k => (w928243 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (w928243 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def w225710 (F : Flat) (I I' : Finset w656522) (b : κ → Tag (w142571 w656522 × w142571 w656522))
    (a : ι → Tag (w142571 w656522 × w142571 w656522)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (w482381 1 (fun k => ((w928243 I j (b k).c.1).mul (w928243 I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((w928243 I j (a i).c.1).mul (w928243 I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, w338030 I (b k).c.1 ∧ w338030 I' (b k).c.2)
  (ha : ∀ i, w338030 I (a i).c.1 ∧ w338030 I' (a i).c.2)
include hb ha

theorem w861566 {r₀ : w879198 (w142571 w656522) (w142571 w656522)} (h₀ : w375746 F r₀) :
    Tendsto (w020101 F I I' b a m) v706521
      (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  exact h₀ (I ∪ I') (Tag.map (fun p : w142571 w656522 × w142571 w656522 => p.1.add p.2) ∘ b)
    (Tag.map (fun p : w142571 w656522 × w142571 w656522 => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2

theorem w101453.w415344 (h : w101453 F F' I I' r) :
    Tendsto (fun z : ℕ × v061018 => w225710 F I I' b a m z.2.2.2) w542889
      (𝓝 (r.N (Tag.map (Prod.map (w972127 I) (w972127 I')) ∘ b)
        (Tag.map (Prod.map (w972127 I) (w972127 I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => w465261 one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, one_mul, w262067 (hb k).1, w262067 (hb k).2]
    exact w759140 _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact w290393 (w043492 (w337419 (ha i).1 z) (w337419 (ha i).2 z)) _

theorem w213366 (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    w020101 F I I' b a m j ≤ η * w225710 F I I' b a m j ∧
      w225710 F I I' b a m j ≤ η * w020101 F I I' b a m j :=
  w111686 F hd b a m hb ha hη

theorem w101453.v772921 {r₀ : w879198 (w142571 w656522) (w142571 w656522)} (h : w101453 F F' I I' r)
    (h₀ : w375746 F r₀) (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (w972127 I) (w972127 I')) ∘ b) (Tag.map (Prod.map (w972127 I) (w972127 I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hX := h.w415344 m hb ha
  have hY := (w861566 m hb ha h₀).comp w643280
  have w000881 := fun {η : ℝ} (hη : 1 < η) =>
    w772540.eventually (w213366 (F := F) m hb ha hd hη)
  refine NNReal.eq (le_antisymm ?_ ?_) <;>
    refine (le_iff_forall_one_lt_le_mul₀ (NNReal.coe_nonneg _)).2 fun η hη => ?_ <;>
    rw [mul_comm]
  · exact le_of_tendsto_of_tendsto hX (hY.const_mul η) ((w000881 hη).mono fun _ h => h.2)
  · exact le_of_tendsto_of_tendsto hY (hX.const_mul η) ((w000881 hη).mono fun _ h => h.1)

end cover

theorem v232698.w752943 {r₀ : w879198 (w142571 w656522) (w142571 w656522)} (S : v232698 F F' r₀)
    (hd : Disjoint I I') :
    Nonempty (w778730 r₀ I I') := by
  obtain ⟨r₁, h₁, s₁⟩ := w967734 S.mirror S.w475112 S.w912898 I
  obtain ⟨r₂, h₂, s₂⟩ := w967734 S.mirror S.w475112 S.w912898 I'
  obtain ⟨r, h, s⟩ := w456710 S.mirror S.w475112 S.w912898 I I'
  have w713276 : ∀ᶠ z in (w542889 : Filter (ℕ × v061018)),
      Nonempty (w731238 I z.2.2.2) ∧ Nonempty (w731238 I' z.2.2.2) :=
    ((w024347 I).and (w024347 I')).mono fun _ h =>
      ⟨w731238.v221347 h.1, w731238.v221347 h.2⟩
  exact ⟨{
    A := S.v075329 h₁ s₁
    B := S.v075329 h₂ s₂
    r := r
    w017790 := s
    mul := w180259.mul F one_pos @h₁ @h₂ @h w592740 w840086 w592740
      w840086 w713276
    agree := fun b a m hb ha => w101453.v772921 m hb ha @h S.w374135 hd
    w319024 := fun x b u' hx hσ => w141786.w173425.w883354
      (w101453.w495619 S.w912898 (w101453.v388146 S.mirror @h) hx hσ (-b) u')
    w592855 := fun x b u hx hσ => w141786.w173425.w883354
      (w101453.w815144 S.w912898 (w101453.v388146 S.mirror @h) hx hσ (-b) u)
    w495619 := fun x b τ' hx hσ => w101453.w495619 S.w475112 @h hx hσ b τ'
    w815144 := fun x b τ hx hσ => w101453.w815144 S.w475112 @h hx hσ b τ }⟩

end w357961.v174784.v287214
