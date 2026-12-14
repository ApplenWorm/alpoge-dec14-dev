module
public import P.M43186
public import P.M57668
public import P.M36442
public import P.M85659
public import P.M20958
public import P.M42818

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace w194402
variable {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ}

def w962726 (hf : 0 < f) (w382319 : w823327 T ω f) (B : w490216 T ω f) : v556251 where
  tow961244 := w382319.Q
  o := w382319.w619113 B
  L := w164282 w382319 B
  w217317 := w618873
  fin := w864596 hf
  w911396 := w763774
  w429455 := w991447
  map_mem' t s h := by classical exact w051349 t s h
  w529293 := w159310
  closed A A' hA h := w701679 hf A A' hA h
  shift := w211715 w382319 B
  shift_add s t κ _ A := w608570 s t κ A
  w067730 s κ _ A A' := w896403 hf s κ A A'
  w415033 s κ _ hs := w704433 hf s κ hs
  w939556 s {ι κ} _ _ t A A' := by
    change w144581 w382319 (-s) (A.1.map t ⊔ A'.1) = (w144581 w382319 (-s) A.1).map t ⊔ w144581 w382319 (-s) A'.1
    rw [w386994 _ (w870619 t _ A.2.1) A'.2.1, w533873 _ t A.2.1]
  w050510 s {ι κ} _ _ t A A' := by
    change w144581 w382319 (-s) (A.1 ⊓ A'.1.v663963 t) = w144581 w382319 (-s) A.1 ⊓ (w144581 w382319 (-s) A'.1).v663963 t
    exact w553331 _ t A.2.1 A'.2.1
  w000929 r {ι κ} _ _ _ t s h A := by
    classical
    exact ⟨w533873 _ t A.2.1, w777125 _ h A.2.1⟩
  w131193 r {ι κ} _ _ A A' := by
    change w144581 w382319 (-r) (A.1.w530411 A'.1) = (w144581 w382319 (-r) A.1).w530411 (w144581 w382319 (-r) A'.1)
    exact w386413 _ A.2.1 A'.2.1
  C := w176785 w382319 B
  w455080 := w149078
  bot_mem' _ _ := w074544
  w944867 := w870619
  w088030 := w603825
  w576429 := w618227
  w857491 r := fun A => w144581 w382319 r A
  w647272 r := fun S hS => w808050 hS r
  w056433 t := fun A => by
    change w144581 w382319 t A.1 = w144581 w382319 (-(-t)) A.1
    rw [neg_neg]
  w181628 t ht := fun S hS => w882382 t ht S hS
  w774946 t φ := fun S hS => w424426 t φ S hS
  w830435 φ := fun S hS => w170497 φ S hS
  w317171 := w401153 hf
  limit S hS h := w763810 hf S hS h
  tails := w727293 hf

variable {w382319 : w823327 T ω f} {B : w490216 T ω f} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem w441938 (t : Matrix κ' κ O) (S : w382319.Q.tov747052.Sub κ) :
    w382319.J κ' (w382319.iso κ' (((w382319.iso κ).symm S).map t)) = w796711 T ω t (w382319.J κ S) := by
  have h := w382319.w330436 t ((w382319.iso κ).symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem w234784 (t : Matrix κ' κ O) (S : w382319.Q.tov747052.Sub κ') :
    w382319.J κ (w382319.iso κ (((w382319.iso κ').symm S).v663963 t)) = w121190 T ω t (w382319.J κ' S) := by
  have h := w382319.w300624 t ((w382319.iso κ').symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem w981905 (t : Matrix κ' κ O) : ∀ S ∈ w176785 w382319 B κ, w382319.iso κ' (((w382319.iso κ).symm S).map t) ∈ w176785 w382319 B κ' := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [w441938]
  exacts [T.w944867 _ _ hS.1, w490216.w231743.v847465 B hS.2 t]

theorem w479953 (t : Matrix κ' κ O) : ∀ S ∈ w176785 w382319 B κ, ∀ S' ∈ w176785 w382319 B κ',
    S ⊓ w382319.iso κ (((w382319.iso κ').symm S').v663963 t) ∈ w176785 w382319 B κ := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [w382319.w654963, w234784]
  exacts [T.w088030 _ _ hS.1 _ hS'.1, w490216.w231743.mono B hS.2 inf_le_left]

theorem w463294 (r : ℝ) (t : Matrix κ' κ O) {S : w382319.Q.tov747052.Sub κ} (hS : S ∈ w176785 w382319 B κ) :
    w144581 w382319 r (w382319.iso κ' (((w382319.iso κ).symm S).map t)) = w382319.iso κ' (((w382319.iso κ).symm (w144581 w382319 r S)).map t) := by
  apply (w382319.J κ').injective
  rw [w596045 (w981905 t S hS), w441938, w441938, w596045 hS]
  exact v556251.w956639 _ _ hS.1

theorem w953201 (r : ℝ) (t : Matrix κ' κ O) {S : w382319.Q.tov747052.Sub κ} (hS : S ∈ w176785 w382319 B κ)
    {S' : w382319.Q.tov747052.Sub κ'} (hS' : S' ∈ w176785 w382319 B κ') :
    w144581 w382319 r (S ⊓ w382319.iso κ (((w382319.iso κ').symm S').v663963 t)) =
      w144581 w382319 r S ⊓ w382319.iso κ (((w382319.iso κ').symm (w144581 w382319 r S')).v663963 t) := by
  apply (w382319.J κ).injective
  rw [w596045 (w479953 t S hS S' hS'), w382319.w654963, w382319.w654963, w234784, w234784, w596045 hS, w596045 hS']
  exact v556251.w333525 _ _ hS.1 hS'.1

theorem w741439 (t : Matrix κ' κ O) :
    w382319.iso κ' (((w382319.iso κ).symm ((w382319.w619113 B).pow κ)).map t) ≤ (w382319.w619113 B).pow κ' := by
  rw [← (w382319.J κ').le_iff_le, w441938, w740236, w740236]
  exact B.op t

end w194402

theorem w658048 [IsDedekindDomain O] {T : v556251} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (w107972 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (w316566 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal O), w946848.IsPrime → ((P : ℕ) : O) ∈ w946848 → w946848 ≠ 𝔓 → ε N ∈ w946848 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (w557112 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ B : w490216 T ω f, B.u = u := by
  classical
  have hε' : w265047 P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem_iff.mpr h2
  obtain ⟨u', hu'⟩ := w090957 T ω hT hε'
  exact ⟨{ u := u, u' := u'
           pure := fun κ _ => (w918381 T ω hT hε hu).1
           pure' := fun κ _ => (w918381 T ω hT hε' hu').1
           w050415 := fun κ _ _ => (w918381 T ω hT hε hu).2
           w202664 := fun κ _ _ => (w918381 T ω hT hε' hu').2
           op := fun t => w458782 T ω hT hε hu t
           sup := fun κ _ => (w221970 T ω hT hε hu hu').1
           inf := fun κ _ => (w221970 T ω hT hε hu hu').2
           rk := fun κ _ => w483677 hT hε 𝔓 val w107972 hP w316566 hε0 hu f hf hcard w557112 κ }, rfl⟩

end w883580.Field
