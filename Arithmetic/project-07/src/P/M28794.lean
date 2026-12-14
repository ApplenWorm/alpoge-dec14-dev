module

public import P.M85926

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.v287214

variable {F F' : Flat} {I I' : Finset w656522} {r : w879198 (v735472 I × v735472 I') (v735472 I × v735472 I')}

abbrev w101453 (F F' : Flat) (I I' : Finset w656522) (r : w879198 (v735472 I × v735472 I') (v735472 I × v735472 I')) : Prop :=
  w180259 F (w542889 : Filter (ℕ × v061018)) 1 (fun c z => (w449032 F' I c.1 z).mul (w449032 F' I' c.2 z))
    (fun k z => (w002935 F I k.1 z).mul (w002935 F I' k.2 z)) r

theorem w733279 {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, v879065 (𝒜 σ)} {u' : C' → ∀ σ, v879065 (ℬ σ)} (h : w023300 𝒰 u) (h' : w023300 𝒰 u') :
    w023300 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [v879065.w540595, max_self] using (h c.1).max (h' c.2)

theorem w456710 (hm : w012116 F F') (hF : F.w735106) (hF' : F'.w735106) (I I' : Finset w656522) :
    ∃ r, w101453 F F' I I' r ∧ r.w633124 := by
  refine w564593 F w542889 one_pos _ _ (w733279 w592740 w592740)
    (w733279 w840086 w840086) fun c k => ?_
  obtain ⟨B, hB⟩ := w080356 hm hF hF' c.1 k.1
  obtain ⟨B', hB'⟩ := w080356 hm hF hF' c.2 k.2
  refine ⟨B * B', ?_⟩
  filter_upwards [hB, hB'] with z hB hB'
  rw [w462091]
  exact mul_le_mul hB hB' (w930260.w068577 F 1 _) ((w930260.w068577 F 1 _).trans hB)

theorem w101453.v388146 (hm : w012116 F F') (h : w101453 F F' I I' r) : w101453 F' F I I' r.v388146 := by
  have h' : w180259 F' (w542889 : Filter (ℕ × v061018)) 1 (fun k z => ((w002935 F I k.1 z).mul (w002935 F I' k.2 z)).v388146)
      (fun c z => ((w449032 F' I c.1 z).mul (w449032 F' I' c.2 z)).v388146) r.v388146 := w180259.v388146 hm @h
  simp only [w255152, w576484] at h'
  exact @h'

theorem w101453.w495619 (hF : F.w735106) (h : w101453 F F' I I' r) {x : w142571 w656522} (hx : w338030 I x)
    (hσ : 0 < w894781 I x) (b : ℝ) (k : v735472 I') : r.w173425 (w200408 I x b, k) (w972127 I w142571.v665726, k) := by
  rw [w957936 hx hσ]
  exact w180259.w495619 F one_pos @h w840086 (Eventually.of_forall fun z => (w990066 z).2) (w191731 hF _) k

theorem w101453.w815144 (hF : F.w735106) (h : w101453 F F' I I' r) {x : w142571 w656522} (hx : w338030 I' x)
    (hσ : 0 < w894781 I' x) (b : ℝ) (k : v735472 I) : r.w173425 (k, w200408 I' x b) (k, w972127 I' w142571.v665726) := by
  rw [w957936 hx hσ]
  exact w180259.w815144 F one_pos @h w840086 (Eventually.of_forall fun z => (w990066 z).2) (w191731 hF _) k

theorem w680809 {S : Type} {𝒰 : Filter S} [𝒰.NeBot] {P Q : S → ℝ} {p q : ℝ} (hP : Tendsto P 𝒰 (𝓝 p))
    (hQ : Tendsto Q 𝒰 (𝓝 q)) (h : ∀ η > (1 : ℝ), ∀ᶠ σ in 𝒰, P σ ≤ η * Q σ ∧ Q σ ≤ η * P σ) : p = q := by
  have key : ∀ {p q : ℝ}, (∀ η > (1 : ℝ), p ≤ η * q) → p ≤ q := fun {p q} hpq => by
    have hlim : Tendsto (fun η : ℝ => η * q) (𝓝[>] 1) (𝓝 (1 * q)) :=
      (tendsto_id.mul_const q).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hpq)
  exact le_antisymm
    (key fun η hη => le_of_tendsto_of_tendsto hP (hQ.const_mul η) ((h η hη).mono fun _ h => h.1))
    (key fun η hη => le_of_tendsto_of_tendsto hQ (hP.const_mul η) ((h η hη).mono fun _ h => h.2))

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (w142571 w656522 × w142571 w656522)}
  {a : ι → Tag (w142571 w656522 × w142571 w656522)}

def w020101 (F : Flat) (I I' : Finset w656522) (b : κ → Tag (w142571 w656522 × w142571 w656522)) (a : ι → Tag (w142571 w656522 × w142571 w656522))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (w482381 1 (fun k => (w928243 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (w928243 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def w225710 (F : Flat) (I I' : Finset w656522) (b : κ → Tag (w142571 w656522 × w142571 w656522)) (a : ι → Tag (w142571 w656522 × w142571 w656522))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (w482381 1 (fun k => ((w928243 I j (b k).c.1).mul (w928243 I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((w928243 I j (a i).c.1).mul (w928243 I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, w338030 I (b k).c.1 ∧ w338030 I' (b k).c.2)
  (ha : ∀ i, w338030 I (a i).c.1 ∧ w338030 I' (a i).c.2)
include hb ha

theorem w861566 {r₀ : w879198 (w142571 w656522) (w142571 w656522)} (h₀ : w375746 F r₀) : Tendsto (w020101 F I I' b a m) v706521
    (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  have h := h₀ (I ∪ I') (Tag.map (fun p : w142571 w656522 × w142571 w656522 => p.1.add p.2) ∘ b)
    (Tag.map (fun p : w142571 w656522 × w142571 w656522 => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2
  exact h.congr fun _ => rfl

theorem w101453.w415344 (h : w101453 F F' I I' r) :
    Tendsto (fun z : ℕ × v061018 => w225710 F I I' b a m z.2.2.2) w542889
      (𝓝 (r.N (Tag.map (Prod.map (w972127 I) (w972127 I')) ∘ b) (Tag.map (Prod.map (w972127 I) (w972127 I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => w465261 one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, w262067 (hb k).1, w262067 (hb k).2, one_mul]
    exact w759140 _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact w290393 (w043492 (w337419 (ha i).1 z) (w337419 (ha i).2 z)) _

theorem w213366 (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    w020101 F I I' b a m j ≤ η * w225710 F I I' b a m j ∧ w225710 F I I' b a m j ≤ η * w020101 F I I' b a m j :=
  w111686 F hd b a m hb ha hη

theorem w101453.v772921 {r₀ : w879198 (w142571 w656522) (w142571 w656522)} (h : w101453 F F' I I' r) (h₀ : w375746 F r₀)
    (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (w972127 I) (w972127 I')) ∘ b) (Tag.map (Prod.map (w972127 I) (w972127 I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hP := (w861566 m hb ha h₀).comp w643280
  have hQ := w101453.w415344 m hb ha @h
  refine NNReal.coe_injective (w680809 hP hQ fun η hη => ?_).symm
  filter_upwards [w772540.eventually (w213366 (F := F) m hb ha hd hη)] with z hz
  rwa [Function.comp_apply]

end cover

theorem w864634 (I I' : Finset w656522) :
    ∀ᶠ z in (w542889 : Filter (ℕ × v061018)), Nonempty (w731238 I z.2.2.2) ∧ Nonempty (w731238 I' z.2.2.2) :=
  ((w024347 I).mono fun _ => w731238.v221347).and ((w024347 I').mono fun _ => w731238.v221347)

theorem v232698.w752943 {r₀ : w879198 (w142571 w656522) (w142571 w656522)} (S : v232698 F F' r₀) (hd : Disjoint I I') :
    Nonempty (w778730 r₀ I I') := by
  obtain ⟨w365380, hA, hsA⟩ := w967734 S.mirror S.w475112 S.w912898 I
  obtain ⟨w769371, hB, hsB⟩ := w967734 S.mirror S.w475112 S.w912898 I'
  obtain ⟨r, h, hs⟩ := w456710 S.mirror S.w475112 S.w912898 I I'
  have h' : w101453 F' F I I' r.v388146 := w101453.v388146 S.mirror @h
  exact ⟨{
    A := S.v075329 @hA hsA
    B := S.v075329 @hB hsB
    r := r
    w017790 := hs
    mul := w180259.mul F one_pos @hA @hB @h w592740 w840086 w592740 w840086
      (w864634 I I')
    agree := fun _ _ m hb ha => w101453.v772921 m hb ha @h S.w374135 hd
    w319024 := fun _ b u hx hσ => w141786.w173425.w883354 (w101453.w495619 S.w912898 @h' hx hσ (-b) u)
    w592855 := fun _ b u hx hσ => w141786.w173425.w883354 (w101453.w815144 S.w912898 @h' hx hσ (-b) u)
    w495619 := fun _ b τ hx hσ => w101453.w495619 S.w475112 @h hx hσ b τ
    w815144 := fun _ b τ hx hσ => w101453.w815144 S.w475112 @h hx hσ b τ }⟩

end w357961.v174784.v287214
