import RangeCriterion
import Primes255
import Checked129To143
import Checked144
import Checked145To160
import Checked161To167
import CheckedOdd169To255

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace TernaryRange

set_option maxRecDepth 4096

private theorem row129 : ExcludesAt 129 ∧ RejectsAt 129 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors129 checked129

private theorem row130 : ExcludesAt 130 ∧ RejectsAt 130 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors130 checked130

private theorem row131 : ExcludesAt 131 ∧ RejectsAt 131 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors131 checked131

private theorem row132 : ExcludesAt 132 ∧ RejectsAt 132 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors132 checked132

private theorem row133 : ExcludesAt 133 ∧ RejectsAt 133 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors133 checked133

private theorem row134 : ExcludesAt 134 ∧ RejectsAt 134 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors134 checked134

private theorem row135 : ExcludesAt 135 ∧ RejectsAt 135 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors135 checked135

private theorem row136 : ExcludesAt 136 ∧ RejectsAt 136 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors136 checked136

private theorem row137 : ExcludesAt 137 ∧ RejectsAt 137 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors137 checked137

private theorem row138 : ExcludesAt 138 ∧ RejectsAt 138 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors138 checked138

private theorem row139 : ExcludesAt 139 ∧ RejectsAt 139 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors139 checked139

private theorem row140 : ExcludesAt 140 ∧ RejectsAt 140 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors140 checked140

private theorem row141 : ExcludesAt 141 ∧ RejectsAt 141 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors141 checked141

private theorem row142 : ExcludesAt 142 ∧ RejectsAt 142 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors142 checked142

private theorem row143 : ExcludesAt 143 ∧ RejectsAt 143 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors143 checked143

private theorem row144 : ExcludesAt 144 ∧ RejectsAt 144 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors144 checked144

private theorem row145 : ExcludesAt 145 ∧ RejectsAt 145 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors145 checked145

private theorem row146 : ExcludesAt 146 ∧ RejectsAt 146 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors146 checked146

private theorem row147 : ExcludesAt 147 ∧ RejectsAt 147 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors147 checked147

private theorem row148 : ExcludesAt 148 ∧ RejectsAt 148 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors148 checked148

private theorem row149 : ExcludesAt 149 ∧ RejectsAt 149 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors149 checked149

private theorem row150 : ExcludesAt 150 ∧ RejectsAt 150 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors150 checked150

private theorem row151 : ExcludesAt 151 ∧ RejectsAt 151 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors151 checked151

private theorem row152 : ExcludesAt 152 ∧ RejectsAt 152 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors152 checked152

private theorem row153 : ExcludesAt 153 ∧ RejectsAt 153 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors153 checked153

private theorem row154 : ExcludesAt 154 ∧ RejectsAt 154 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors154 checked154

private theorem row155 : ExcludesAt 155 ∧ RejectsAt 155 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors155 checked155

private theorem row156 : ExcludesAt 156 ∧ RejectsAt 156 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors156 checked156

private theorem row157 : ExcludesAt 157 ∧ RejectsAt 157 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors157 checked157

private theorem row158 : ExcludesAt 158 ∧ RejectsAt 158 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors158 checked158

private theorem row159 : ExcludesAt 159 ∧ RejectsAt 159 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors159 checked159

private theorem row160 : ExcludesAt 160 ∧ RejectsAt 160 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors160 checked160

private theorem row161 : ExcludesAt 161 ∧ RejectsAt 161 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors161 checked161

private theorem row162 : ExcludesAt 162 ∧ RejectsAt 162 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors162 checked162

private theorem row163 : ExcludesAt 163 ∧ RejectsAt 163 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors163 checked163

private theorem row164 : ExcludesAt 164 ∧ RejectsAt 164 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors164 checked164

private theorem row165 : ExcludesAt 165 ∧ RejectsAt 165 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors165 checked165

private theorem row166 : ExcludesAt 166 ∧ RejectsAt 166 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors166 checked166

private theorem row167 : ExcludesAt 167 ∧ RejectsAt 167 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors167 checked167

private theorem row169 : ExcludesAt 169 ∧ RejectsAt 169 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors169 checked169

private theorem row171 : ExcludesAt 171 ∧ RejectsAt 171 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors171 checked171

private theorem row173 : ExcludesAt 173 ∧ RejectsAt 173 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors173 checked173

private theorem row175 : ExcludesAt 175 ∧ RejectsAt 175 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors175 checked175

private theorem row177 : ExcludesAt 177 ∧ RejectsAt 177 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors177 checked177

private theorem row179 : ExcludesAt 179 ∧ RejectsAt 179 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors179 checked179

private theorem row181 : ExcludesAt 181 ∧ RejectsAt 181 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors181 checked181

private theorem row183 : ExcludesAt 183 ∧ RejectsAt 183 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors183 checked183

private theorem row185 : ExcludesAt 185 ∧ RejectsAt 185 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors185 checked185

private theorem row187 : ExcludesAt 187 ∧ RejectsAt 187 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors187 checked187

private theorem row189 : ExcludesAt 189 ∧ RejectsAt 189 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors189 checked189

private theorem row191 : ExcludesAt 191 ∧ RejectsAt 191 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors191 checked191

private theorem row193 : ExcludesAt 193 ∧ RejectsAt 193 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors193 checked193

private theorem row195 : ExcludesAt 195 ∧ RejectsAt 195 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors195 checked195

private theorem row197 : ExcludesAt 197 ∧ RejectsAt 197 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors197 checked197

private theorem row199 : ExcludesAt 199 ∧ RejectsAt 199 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors199 checked199

private theorem row201 : ExcludesAt 201 ∧ RejectsAt 201 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors201 checked201

private theorem row203 : ExcludesAt 203 ∧ RejectsAt 203 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors203 checked203

private theorem row205 : ExcludesAt 205 ∧ RejectsAt 205 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors205 checked205

private theorem row207 : ExcludesAt 207 ∧ RejectsAt 207 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors207 checked207

private theorem row209 : ExcludesAt 209 ∧ RejectsAt 209 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors209 checked209

private theorem row211 : ExcludesAt 211 ∧ RejectsAt 211 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors211 checked211

private theorem row213 : ExcludesAt 213 ∧ RejectsAt 213 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors213 checked213

private theorem row215 : ExcludesAt 215 ∧ RejectsAt 215 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors215 checked215

private theorem row217 : ExcludesAt 217 ∧ RejectsAt 217 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors217 checked217

private theorem row219 : ExcludesAt 219 ∧ RejectsAt 219 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors219 checked219

private theorem row221 : ExcludesAt 221 ∧ RejectsAt 221 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors221 checked221

private theorem row223 : ExcludesAt 223 ∧ RejectsAt 223 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors223 checked223

private theorem row225 : ExcludesAt 225 ∧ RejectsAt 225 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors225 checked225

private theorem row227 : ExcludesAt 227 ∧ RejectsAt 227 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors227 checked227

private theorem row229 : ExcludesAt 229 ∧ RejectsAt 229 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors229 checked229

private theorem row231 : ExcludesAt 231 ∧ RejectsAt 231 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors231 checked231

private theorem row233 : ExcludesAt 233 ∧ RejectsAt 233 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors233 checked233

private theorem row235 : ExcludesAt 235 ∧ RejectsAt 235 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors235 checked235

private theorem row237 : ExcludesAt 237 ∧ RejectsAt 237 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors237 checked237

private theorem row239 : ExcludesAt 239 ∧ RejectsAt 239 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors239 checked239

private theorem row241 : ExcludesAt 241 ∧ RejectsAt 241 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors241 checked241

private theorem row243 : ExcludesAt 243 ∧ RejectsAt 243 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors243 checked243

private theorem row245 : ExcludesAt 245 ∧ RejectsAt 245 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors245 checked245

private theorem row247 : ExcludesAt 247 ∧ RejectsAt 247 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors247 checked247

private theorem row249 : ExcludesAt 249 ∧ RejectsAt 249 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors249 checked249

private theorem row251 : ExcludesAt 251 ∧ RejectsAt 251 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors251 checked251

private theorem row253 : ExcludesAt 253 ∧ RejectsAt 253 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors253 checked253

private theorem row255 : ExcludesAt 255 ∧ RejectsAt 255 30 :=
  certifyRow (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) VerifiedPrimes.factors255 checked255

private def lengths : List ℕ :=
  [129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 193, 195, 197, 199, 201, 203, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255]

private theorem certified {L : ℕ} (h : L ∈ lengths) : ExcludesAt L ∧ RejectsAt L 30 := by
  simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row138
  · exact row139
  · exact row140
  · exact row141
  · exact row142
  · exact row143
  · exact row144
  · exact row145
  · exact row146
  · exact row147
  · exact row148
  · exact row149
  · exact row150
  · exact row151
  · exact row152
  · exact row153
  · exact row154
  · exact row155
  · exact row156
  · exact row157
  · exact row158
  · exact row159
  · exact row160
  · exact row161
  · exact row162
  · exact row163
  · exact row164
  · exact row165
  · exact row166
  · exact row167
  · exact row169
  · exact row171
  · exact row173
  · exact row175
  · exact row177
  · exact row179
  · exact row181
  · exact row183
  · exact row185
  · exact row187
  · exact row189
  · exact row191
  · exact row193
  · exact row195
  · exact row197
  · exact row199
  · exact row201
  · exact row203
  · exact row205
  · exact row207
  · exact row209
  · exact row211
  · exact row213
  · exact row215
  · exact row217
  · exact row219
  · exact row221
  · exact row223
  · exact row225
  · exact row227
  · exact row229
  · exact row231
  · exact row233
  · exact row235
  · exact row237
  · exact row239
  · exact row241
  · exact row243
  · exact row245
  · exact row247
  · exact row249
  · exact row251
  · exact row253
  · exact row255

private theorem membership :
    ∀ i : Fin 256, 129 ≤ (i : ℕ) → (i.val ≤ 167 ∨ i.val%2 = 1) → (i : ℕ) ∈ lengths := by
  decide +kernel

/-- No ternary square shift exists at any covered length. In fact every parity-compatible
divisor in the size window already produces a digit 2 among the lowest 30 places. -/
theorem verifiedRange {L : ℕ} (hlow : 129 ≤ L)
    (scope : L ≤ 167 ∨ (L ≤ 255 ∧ L%2 = 1)) : ExcludesAt L ∧ RejectsAt L 30 := by
  let i : Fin 256 := ⟨L, by omega⟩
  apply certified
  exact membership i hlow (by dsimp [i]; omega)

#print axioms verifiedRange
#print axioms cutoff_sharp_at_144
#print axioms cutoff_fails_at_168

end TernaryRange
