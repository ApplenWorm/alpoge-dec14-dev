module

public import P.M75012

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784

instance : w652370.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in w652370, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

def w380103 : Ultrafilter (ℕ × ℕ) := Ultrafilter.of w652370

structure w928997 (F : Flat) (I : Finset w656522) (E : Finset ℝ) where
  Φ : ℕ × ℕ → w315049 (w992292 E)
  w528688 : ∀ p, 0 < p.1 → (Φ p).G = Flat.w844658 (w420562 E p.2 p.1)
  w254167 : ∀ p S, (Φ p).g S = F.g fun v : S => w420562 E p.2 p.1 v
  le : ∀ p {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
    (Φ p).val T ≤ F.val (w156992 T (w420562 E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 w656522 ρ κ), s.v225906 (v349236 I E) →
    ∃ K : ℝ, ∀ᶠ p in w652370, |w926334 (Φ p) s I p.2 p.1| ≤ K

open Classical in
def w928997.q {F : Flat} {I : Finset w656522} {E : Finset ℝ} (Φ : w928997 F I E) : w473935 w656522 := fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (w380103 : Filter (ℕ × ℕ)) fun p => w926334 (Φ.Φ p) s I p.2 p.1
  else 0

theorem w928997.w168369 {F : Flat} {I : Finset w656522} {E : Finset ℝ} (Φ : w928997 F I E) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) :
    Tendsto (fun p => w926334 (Φ.Φ p) s I p.2 p.1) w380103 (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  have hmem : ∀ᶠ p in (w380103 : Filter (ℕ × ℕ)), w926334 (Φ.Φ p) s I p.2 p.1 ∈ Set.Icc (-K) K :=
    (hK.mono fun _ h => abs_le.1 h).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (w380103.map _) (le_principal_iff.2 hmem)
  have hfin : Finite ρ ∧ Finite κ := ⟨inferInstance, inferInstance⟩
  rw [w928997.q, dite_eq_left hfin, Subsingleton.elim (@Fintype.ofFinite ρ hfin.1) ‹_›,
    Subsingleton.elim (@Fintype.ofFinite κ hfin.2) ‹_›]
  exact tendsto_nhds_limUnder ⟨a, ha⟩

section w727006
variable (I : Finset w656522) (E : Finset ℝ) (f : w473935 w656522)

def w676393 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
  (q : Matrix κ κ' ℤ), s.v225906 (v349236 I E) → s'.v225906 (v349236 I E) → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

def w152417 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : w911996 w656522 ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 w656522 ρ' κ'), s.v225906 (v349236 I E) →
  s'.v225906 (v349236 I E) → (s.v108763 u s').v225906 (v349236 I E) → f (s.v078602 s') ≤ f (s.v108763 u s')

def w935700 (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  (s : w911996 w656522 ρ κ) (i : κ), s.v225906 (v349236 I E) → (s.w680292 i ℓ 1).v225906 (v349236 I E) → f (s.w680292 i ℓ 1) = f s

def w951687 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') (g : Equiv.Perm (v257026 w656522)), s.v225906 (v349236 I E) →
  s'.v225906 (v349236 I E) → Renaming g I → f ((s.w809305 (w142571.move g)).v078602 s') = f (s.v078602 s')

def w940818 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') (I₁ I₂ : Finset w656522) (x' : w142571 w656522),
  s.v225906 (v349236 I E) → s'.v225906 (v349236 I E) → s.w662836 I₁ → v349236 I E x' → x'.w892331 I₂ → Disjoint I₁ I₂ →
  I₁ ⊆ I → I₂ ⊆ I → f ((s.w809305 fun x => x.add x').v078602 s') = f (s.v078602 s')

def w313198 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') (c : ℝ), s.v225906 (v349236 I E) → s'.v225906 (v349236 I E) →
  f ((s.w232864 fun i => s.β i + c).v078602 s') = f (s.v078602 s') + Fintype.card ρ * c

def w807630 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ'), s.v225906 (v349236 I E) → s'.v225906 (v349236 I E) →
  f (s.v078602 s') ≤ f s + f s'

def w306711 : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 w656522 ρ κ),
  s.v225906 (v349236 I E) → f (s.v078602 s) = 2 * f s

def w597304 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ'), s.v225906 (v349236 I E) → s'.v225906 (v349236 I E) →
  f (s.v078602 s') = f s + f s'

def w700316 : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → w142571 w656522) (β : ρ → ℝ),
  (∀ j, v349236 I E (x j)) → f (w911996.v930599 x β) = ∑ j, β j

def w048028 (J : w473935 w656522) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 w656522 ρ κ),
  s.v225906 (v349236 I E) → f s ≤ J s

def w679511 (J : w473935 w656522) (P : Finset ℕ) (Δ : ℕ → w473935 w656522) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 w656522 ρ κ), s.v225906 (v349236 I E) →
    ∀ ε > 0, ∃ sh w, w049128 J s sh ∧ w492976 s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ w082968 s.v w + ε

structure w079664 (J : w473935 w656522) (ℓ : ℕ) : Prop where
  mono : w676393 I E f
  w881442 : w152417 I E f
  prime : w935700 I E f ℓ
  move : w951687 I E f
  context : w940818 I E f
  raise : w313198 I E f
  le : w048028 I E f J
end w727006

end w357961.v174784
