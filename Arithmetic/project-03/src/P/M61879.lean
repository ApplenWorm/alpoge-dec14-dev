module
public import P.M79888
public import P.M44464
public import P.M88076
public import P.M50816
public import P.M75432
public import P.M48748
public import P.M28473
public import P.M00378
public import P.M02661
public import P.M26299
public import P.M99104
public import P.M68544
public import P.M70257
public import P.M09472
public import P.M59583
public import P.M43946
public import P.M97630
public import P.M23800
public import P.M59233
public import P.M08723
public import P.M10158
public import P.M13411
public import P.M43089
public import P.M12162
public import P.M39067
public import P.M63672
public import P.M01256
public import P.M53752
public import P.M92115
public import P.M18396
public import P.M43436
public import P.M72544
public import P.M68133
public import P.M11528
public import P.M50940
public import P.M37290
public import P.M00744
public import P.M03492
public import P.M76833
public import P.M49842
public import P.M19045
public import P.M10467
public import P.M05717

@[expose] public section

noncomputable section

namespace w439130.w611278

def w008721 (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + 1

def w602341 (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + (G (2 * s) + 1) * s

def w743582 (B G : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  w796410 B (w549131 (w008721 G))
    (w360374 (w008721 G) (w602341 G))
    (fun _ _ => 0) w293401 (fun _ => 0) w513131

def w895797 (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  w102716 (w969047 G₁ G₂ (w008721 G))
    (w743582 B G)

def w588274 (N _n a a' : ℕ) : ℕ :=
  w952845 w581128
    (w171150.bound w435820 w638075
      w678226 w121885 w593693)
    (w353184 w276413 w054111)
    (fun N => w942717 (w054111 N) N) w908865
    (fun N => w997889 N (w833565 N) (w756262 N)
      (w382128 N) (w593693 N))
    (w652769 w054111)
    (fun N => w154639 (N, w054111 N))
    (fun N _ => w667287 w054111 N) w028481 N a a'

def w653052 (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  w732099 (w895797 B G G₁ G₂) w729953
    w152490 (fun _ _ => 0) (fun n => 2 * (n + 1)) w588274
    w581128

theorem w665155 :
    w891959 (fun n => 2 * (n + 1)) w588274 :=
  w130759 _ _ _ _ _ _ _ _ _ _ w125993
    (w938851 _ _ _ _ _ w158548
      w462334 w528994
      w875303 w759061)
    (w675710 _ _ w950274
      w770769)
    (w320356 _ w770769)
    (w596560 _ _ _ _ _ _ w150927
      w114974 w843105 w875303
      w759061)
    (w361010 _ _ w950274
      w770769)
    (w094296 _ w770769) w218346
    (w192725 _ w770769) w094663
    w524170

theorem w209080 {B G G₁ G₂ : ℕ → ℕ} (hB : w439130.w109773 B)
    (hS : w439130.w364882.v334149 G) (w065958 : w439130.w364882.v129817 G₂)
    (w186936 : w439130.w250134.w618655.w815477 G₁) :
    w649690 (w895797 B G G₁ G₂) := by
  have hM := w164163 w740300 G hS
  have w513829 := w106476 _ _ hM
  have hL := w086042 B _ _ _ _ _ _ hB w513829 w171221
  have hT := w086310 G₁ G₂ _ _ w186936 w098731 hM w065958
  exact w349717 _ _ hT hL

theorem w441968 {B G G₁ G₂ : ℕ → ℕ} (hB : w439130.w109773 B)
    (hS : w439130.w364882.v334149 G) (w065958 : w439130.w364882.v129817 G₂)
    (w186936 : w439130.w250134.w618655.w815477 G₁) :
    w371875 (w653052 B G G₁ G₂) :=
  w755763 _ _ _ _ _ _ _ (w209080 hB hS w065958 w186936)
    w517460 w689583 w391812
    w873059 w873714
    w153020 w963496 w665155
    w130176 w125993

theorem w825161 {B G G₁ G₂ G' M₀ : ℕ → ℕ} (hB : w439130.w109773 B)
    (hS : w439130.w364882.v334149 G) (w065958 : w439130.w364882.v129817 G₂)
    (w186936 : w439130.w250134.w618655.w815477 G₁) (hθ : w760517 G' M₀) :
    w817843 M₀ (w555207 G' w041511
      (w653052 B G G₁ G₂)) :=
  w385786 _ _ _ _ hθ (w441968 hB hS w065958 w186936)
    w581218 w224602

theorem w744429 {B G G₁ G₂ G' M₀ M₂ : ℕ → ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : w439130.w109773 B) (hS : w439130.w364882.v334149 G)
    (w065958 : w439130.w364882.v129817 G₂) (w186936 : w439130.w250134.w618655.w815477 G₁)
    (hθ : w760517 G' M₀) (h₁ : w770433 M₁ C₁) (h₂ : w576229 M₂)
    (hd : w074458) :
    w316655 (w911269 M₁ M₂ M₀)
      (w919372 C₁ (w555207 G' w041511
        (w653052 B G G₁ G₂))) :=
  w122694 h₁ h₂ (w825161 hB hS w065958 w186936 hθ) hd

theorem w525054 {G F : ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} (hG : Computable G)
    (hF : Computable F) (hC : Computable fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => w555207 G F C x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold w555207
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hg : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hn : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hM : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have w121071 : Computable fun x : ℕ × ℕ × ℕ × ℕ => G (x.1 + x.2.2.1) := hG.comp (add.comp hg hM)
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1 :=
    add.comp (add.comp (add.comp w121071 hg) (mul.comp hg w121071)) (Computable.const 1)
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => F (G (x.1 + x.2.2.1)) * x.2.2.2 :=
    mul.comp (hF.comp w121071) hd
  have w660189 : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      C (G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1)
        (F (G (x.1 + x.2.2.1)) * x.2.2.2) x.2.1 :=
    hC.comp (Computable.pair hN (Computable.pair hD hn))
  exact mul.comp hd w660189

theorem w953323 (B : ℕ → ℕ) (hB : Computable B) (hC : w439130.w109773 B)
    {G' M₀ : ℕ → ℕ} (w667526 : Computable G') (w790470 : Computable M₀) (hθ : w760517 G' M₀)
    {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ} (w930309 : Computable₂ M₁)
    (w256463 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (w606080 : Computable M₂) (h₁ : w770433 M₁ C₁) (h₂ : w576229 M₂)
    (hd : w074458) : w008643 := by
  obtain ⟨C, w591178, hS⟩ := w197821 B hB hC
  obtain ⟨F, cF, hF⟩ := w255203
  have h₈ := w385786 G' M₀ F C hθ hS hF w224602
  exact w105247 w930309 w256463 w606080 w790470 (w525054 w667526 cF w591178) h₁ h₂ h₈ hd

end w439130.w611278
