module

public import P.M02262
public import P.M00904
public import P.M07105

@[expose] public section

namespace w357961.v810778.v900361.v895175
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : w892357} {D w886607 X Λ R : Type} [Fintype D] [Fintype w886607] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : w227138 D w886607 → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : w227138 D w886607 → X → (R → F) → ℕ} {V : (R → F) → (𝒜.w435135 → 𝒜.W) → w654877}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (w161820 D w886607 × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R → F) (g : w161820 D w886607)
def v923614 (j : Fin z) : w559729 := fun b => ω (bit ((g, o), j) b)
def v665522 : w236054 :=
  (w377696 (n · · ω) o g, fun row => o097893 (w394176 row (w910061 (w377696 (n · · ω) o g)) fun j => v775217 (v923614 bit o ω g j)))
def w797592 : ℕ := o097893 fun j : Fin z => j < w910061 (w377696 (n · · ω) o g) ∧ (v775217 (v923614 bit o ω g j)).isRight

variable {n} {Γ : v479324 (Fin z) z}
lemma w500362 (hn : ∀ k o, w300739 Γ c (n k o)) :
    w300739 Γ (card (w161820 D w886607) * (14 * c + 1400 + 2) + (14 * c + 1400)) (v665522 n bit o) := by
  refine w300739.v361912 fun g => ?_
  have len : w300739 Γ _ fun ω => w377696 (n · · ω) o g := (hn (v994369 g) o).v908891 (hn (v357555 g) o)
  exact (len.v908891 (w300739.v361912 fun row => len.w469410 (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < w910061 s ∧ t.2 < w307730 row (v775217 b)) (w943200.fin.v227210 (w943200.w220534 _)))).mono (by simp; omega)
end data

def w305149 (π : D → Equiv.Perm X) (cl : w227138 D w886607 → Bool → Fin 𝒜.z → Λ) (n : w227138 D w886607 → X → (R → F) → ℕ)
    (bit : (w161820 D w886607 × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → w654877)
    (ω : R → F) (a : X × w084172 D w886607 → Λ → 𝒜.W) : w654877 :=
  v777704 (w433116 π cl (n · · ω) a) * ∏ g, ∏ o, w008801 (𝓦 := 𝒜.w020218) ψ (w910061 (w377696 (n · · ω) o g))
    (w383179 cl g (w377696 (n · · ω) o g)) (fun j => v775217 (v923614 bit o ω g j))
    (∀ j : Fin 𝒜.z, w015331 (j < w910061 (w377696 (n · · ω) o g)) (v923614 bit o ω g j)) fun v => a (w908756 π g v o)

abbrev w980239 {U : Type} (w501155 : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim w501155 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma v891008 {w501155 : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → w654877} (ok : 𝒜.v364617)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, w279396 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : v162585 𝒜.P 𝒜.k 𝒜.f w501155 V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × w084172 D w886607) * 𝒜.Γ.v115716 c ≤ 𝒜.nb) (h3 : card ((w161820 D w886607 × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : v568754 𝒜 c N (w767388 𝒜.σ₁ w501155) V fun ω (a : X × w084172 D w886607 → Λ → 𝒜.W) => v777704 (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (w855738 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (w855738 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', v162585 𝒜.P (𝒜.k + 1) 𝒜.f (w980239 (U := (w161820 D w886607 × X) × Fin 𝒜.z) w501155 (𝒜.P.i₀ + 𝒜.k)) V' ∧
      v568754 (𝒜.next 1) c N (w767388 𝒜.σ₁ (w980239 w501155 (𝒜.P.i₀ + 𝒜.k))) V'
        (w305149 (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := v568754.v791119 (U := (w161820 D w886607 × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => w433116 π cl (n · · κ) a) _
    (fun κ a u => w541791 (ψ · (w395860 π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < w910061 (w377696 (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => w698452 (ψ · (w395860 π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < w910061 (w377696 (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => w395466 (ok.1 ▸ hψ _)) (fun κ a u => w857964) (fun κ a u b => w272757) h1 h2 h3
    (h.congr fun κ a => by rw [w781523, w123454]; exact (w279204 (w891283 (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [w305149, Fintype.prod_prod_type (α₁ := w161820 D w886607 × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (w123234 _).symm)

variable {bit : (w161820 D w886607 × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma w608514 (A : w383603 𝒜.W) (o : X) (hμ : w300739 𝒜.Γ c₁ (v665522 n bit o)) (g : w161820 D w886607) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    w300739 𝒜.Γ (19 * c₁ + 6000) fun ω => w470249 (𝓦 := 𝒜.w020218) A (!opt (v665522 n bit o ω)) (w910061 (w377696 (n · · ω) o g))
      (w383179 cl g (w377696 (n · · ω) o g)) (fun j => v775217 (v923614 bit o ω g j))
      (∀ j : Fin 𝒜.z, w015331 (j < w910061 (w377696 (n · · ω) o g)) (v923614 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.w469410 (fun j => bit ((g, o), j)) (fun j s b => ¬ w015331 (j < w910061 (s g).1) b) w943200.fin).map
      fun m _ => v777704 (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have w683356 := w300739.v361912 fun i : Fin 8 => hμ.w469410 (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < w910061 (s g).1 ∧ t.2 < w307730 (!opt s) (v775217 b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (w943200.fin.v227210 (w943200.w220534 _))
    refine ((((hμ.v908891 (w300739.w365392 (bit ((g, o), j)))).v908891 w683356).map fun s => w511624 (𝓦 := 𝒜.w020218) A (!opt s.1.1)
      (w910061 (s.1.1 g).1) (w383179 cl g (s.1.1 g).1) v j (v775217 s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [w470249, Option.elim, v857391, ← w831099]; rfl

lemma v629579 {A : w383603 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → w654877} (hA : ∀ row s side, 𝒜.w588642 _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (w633581 row side p.1) p.2) θ))
    (hμ : ∀ o, w300739 𝒜.Γ c₁ (v665522 n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : v568754 𝒜 c N G V (w305149 π cl n bit ψ)) :
    v568754 𝒜 (c + card (w161820 D w886607 × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 * B + 4 * card (w161820 D w886607) * card X)) G V
      fun ω a => v777704 (w499679 π cl (n · · ω) (v665522 n bit · ω) (fun o => opt (v665522 n bit o ω)) a) := by
  refine (v568754.w172888 (w528174 := fun ω a => v777704 (w433116 π cl (n · · ω) a)) ((w943200.w220534 Bool).v227210 w943200.fin) ?_ (w908756 π) (w618985 π)
    (fun g o v u => ?_) (fun g o => w608514 A o (hμ o) g)
    (fun g o ω => w009546 (𝓦 := 𝒜.w020218) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (w123454 ..).symm
  · have := 𝒜.hz.out; simp [w943200]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => w136402 (w910061 (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := w768196 (n := (n · · ω)) o g; have := hn (v994369 g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (v994369 g) o ω ≤ B := le_trans (by rw [w188716]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, w910061 (w377696 (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (v994369 g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (w768196 (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma w418340 {μ : X → (R → F) → w161820 D w886607 → w236054} {op : X → (R → F) → Bool} (hn : ∀ k o, w300739 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, w300739 𝒜.Γ c₁ (μ o)) (ho : ∀ o, w300739 𝒜.Γ c₁ (op o)) (q p o) :
    w300739 𝒜.Γ (card (w050441 D w886607) * (c₁ + 2) + 3 * c₁ + 4) fun ω => w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((w300739.v361912 fun k : w050441 D w886607 => hn k o).v908891 ((ho o).v908891 (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => w460752 cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).v908891 (ho o)).mono (by omega)).map fun s => w990332 cl s.1 s.2 g p

lemma w393974 {μ : X → (R → F) → w161820 D w886607 → w236054} {op : X → (R → F) → Bool} (ho : ∀ o, w300739 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = w377696 (n · · ω) o g)
    (h : v568754 𝒜 c N G V fun ω a => v777704 (w499679 π cl (n · · ω) (μ · ω) (op · ω) a)) :
    v568754 𝒜 (card (w084172 D w886607 × w084172 D w886607) + c + 2 * c₁ + 414) N G V fun ω (a : X → w201609 D w886607 Λ 𝒜.z → 𝒜.W) =>
      v777704 (∀ q o p (j : Fin 𝒜.z), j < (w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (w356495 π q (w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (w356495 π q (w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.v485645 (fun ω x => v380217 π (op x.1 ω) x) (fun y => ((v075571 π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [v380217])
    fun y => (ho ((v075571 π y.2.2)⁻¹ y.1)).map fun s => v380217 π s ((v075571 π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => w279204 (w181795 (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {w501155 : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma w997852 (h : w767388 σ (w980239 w501155 i) ω) : w767388 σ w501155 fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma w343827 (h : w767388 σ (w980239 w501155 i) ω) (b : Bool) : o097893 (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good

lemma w633090 {σ : ℕ} {ω : R → F} (h : ∀ b, o097893 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, w797592 n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have one : ∀ o g, w797592 n bit o ω g ≤ ∑ b, o097893 fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [w797592, w088442, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (w743616 h0.2) (by simp [v923614, *])
  have all : ∑ o, ∑ g, w797592 n bit o ω g ≤ 2 * σ := calc
    _ ≤ ∑ b, o097893 fun u => ω (bit u (.inl b)) = 1 := by
      simp only [w388438 (α := w161820 D w886607 × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * w797592 n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((w623061 fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma w674304 {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, o097893 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((w236842 π cl (n · · ω) (v665522 n bit · ω) (fun o => opt (v665522 n bit o ω)) q p o).v204373 : ℝ)) ^ 2 / v490912 q ≤
      (1 + δ) * (Ψ / 640 + card (w161820 D w886607) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((w236842 π cl (n · · ω) (v665522 n bit · ω) (fun o => opt (v665522 n bit o ω)) q p o).v204373 : ℝ)) ^ 2 /
      v490912 q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (w161820 D w886607)) +
        (1 + δ⁻¹) * ∑ g, (w797592 n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := w966590 hδ (v665522 n bit o ω) (w797592 n bit o ω) fun g =>
      w916421 (c := w910061 (w377696 (n · · ω) o g))
        (by have := w768196 (n := (n · · ω)) o g; have := hn (v994369 g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : w050441 D w886607, (n k o ω : ℝ) ^ 2 := by positivity
    rw [w093625, w188716]
    simp only [v665522, w377696] at h1 ⊢
    linarith
  have w312980 : ∑ o, ∑ g, (w797592 n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast w633090 h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end w357961.v810778.v900361.v895175
