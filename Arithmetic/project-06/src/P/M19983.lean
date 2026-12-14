module
public import P.M23309

@[expose] public section

noncomputable section
namespace w439130
open v896959

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem w947723 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem w040872 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem v100079 (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem w004186 (c : ℕ) : Computable fun _ : α => c := Computable.const c

theorem w806434 {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => w807948 (d a) (t a) :=
  w040872 (w040872 (w004186 22) (w947723 ht (w004186 2))) (v100079 (w004186 2) (w947723 hd (w004186 2)))
theorem w586775 (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => w900349 s (d a) (t a) :=
  w040872 (w040872 (w004186 (40 * (s + 1))) (w947723 ht (w004186 2))) (v100079 (w004186 2) (w947723 hd (w004186 2)))
theorem w061060 (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => w500368 (d a) (r a) s (l a) (m a) (κ a) :=
  w040872 (w040872 (w040872 (w004186 100) hd) (v100079 hr (w004186 4)))
    (w947723 (w040872 (w040872 (w004186 8) (v100079 (w947723 hm (w004186 1)) (w004186 2))) (w947723 (w947723 hl (w004186 s)) (w004186 1)))
      (w040872 (v100079 (w040872 (w004186 8) hd) (w947723 hd (w004186 1))) (w947723 hκ (w004186 1))))
theorem w246953 {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (w513829 : Computable J) (hQ : Computable Q) : Computable fun a => w466947 cF (d a) (t a) (J a) (Q a) :=
  w947723 (w947723 (w947723 (w040872 (w806434 hd ht) (hc.comp hd (w806434 hd ht))) w513829) hQ) (w004186 1)
end Calculus

theorem w268975 {w468242 w949398 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (w591178 : Computable w468242) (w752463 : Computable w949398)
    (cc : Computable₂ cF) (hM : w032986) (hE : w975204) (hC : w574104 w468242) (hO : w872128 w949398)
    (hF : w797187 cF) (hA : w292731) (hG : w198344) : w351061.w593162 := by
  obtain ⟨B, w010438, w734432, hB⟩ := hM
  obtain ⟨s, w187845, kf, cm, w292559, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t))
  have cl := w586775 s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    w061060 s Computable.fst (w806434 Computable.fst Computable.snd) cl (cm.comp cl) (w292559.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => w949398 (k a.1 a.2) := w752463.comp hk
  have h2 : Computable fun a : ℕ × ℕ => w468242 (w949398 (k a.1 a.2)) := w591178.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (w468242 (w949398 (k a.1 a.2))) := w010438.comp h2
  refine ⟨fun d t => w466947 cF d t ((B (w468242 (w949398 (k d t))) + B (w468242 (w949398 (k d t))) + 1) * w468242 (w949398 (k d t)))
    (((B (w468242 (w949398 (k d t))) + 1) * w468242 (w949398 (k d t)) + 1) * w949398 (k d t)),
    w246953 cc Computable.fst Computable.snd (w040872 (w947723 (w947723 h3 h3) (w004186 1)) h2)
      (w040872 (w947723 (w040872 (w947723 h3 (w004186 1)) h2) (w004186 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact w622566 _ _
  obtain ⟨𝒯, hT, h⟩ := w209850 hC hO hF hA hG hd (hs (w900349 s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (w734432 (hT T hT').2) (w734432 (hT T hT').2)

end w439130
